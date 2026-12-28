import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D12
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P14
import CritFPTAS.ahm2bN_revLab_law

/-! # P23. Recovering a paid suffix from a reverse observation

The predecessor links of R17 recover the departure keys in both the real
and the patched terminal report. The walk induction follows the argument
of ConcreteCA1S2SlotD7Rewind with the reports of D12. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 D12
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {P : DirectedProblem V d}

section Walk

variable {w : Word d t} {st : WalkState V}

/-- A vertex cannot have been overwritten by a later departure on a live path. -/
theorem past_key (hr : P.run w = some st) (i : Fin t) :
    P.pastType w (depKey P w i).1 = some (depKey P w i).2 := by
  induction t generalizing st with
  | zero => exact i.elim0
  | succ t ih =>
    rw [DirectedProblem.run] at hr
    obtain ⟨v,hv,-⟩ := Option.bind_eq_some_iff.mp hr
    rw [P.pastType_succ_of_run w hv]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [depKey, hv]
    · have hne : v.cur ≠ (depKey P w j.succ).1 := by
        obtain ⟨u,hu,hs⟩ := run_stepHist_sub P t (Fin.tail w) v hv j
        simp only [depKey, stepHist_succ, hu]
        intro h
        have hmem := hs (P.run_inv _ _ hv).cur_mem
        rw [h] at hmem
        exact (notMem_erase _ _) hmem
      rw [if_neg hne]
      exact ih hv j

theorem last_pred (w : Word d (t+1)) (hr : P.run w = some st) :
    st.pred = some (depKey P w 0).1 := by
  rw [DirectedProblem.run] at hr
  obtain ⟨v,hv,hs⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨u,-,-,rfl⟩ := P.step_eq_some hs
  simp only [depKey, stepHist_zero, hv]

theorem prior_key (hr : P.run w = some st) (i : ℕ) (hi : i+1 < t) :
    (depKey P w ⟨i,by omega⟩).2.1 = some (depKey P w ⟨i+1,hi⟩).1 := by
  induction t generalizing i st with
  | zero => omega
  | succ t ih =>
    rw [DirectedProblem.run] at hr
    obtain ⟨v,hv,-⟩ := Option.bind_eq_some_iff.mp hr
    cases i with
    | zero =>
      cases t with
      | zero => omega
      | succ t =>
        change (depKey P w 0).2.1 = some (depKey P (Fin.tail w) 0).1
        simp only [depKey, stepHist_zero, hv]
        exact last_pred (Fin.tail w) hv
    | succ i => exact ih hv i (by omega)

/-- The past type and address of the (i+1)st entry are fixed by the path. -/
theorem verified_key (hr : P.run w = some st) {o : TrialReport V d}
    (ho : ∀ e ∈ o, e.2 = P.pastType w e.1) (hv : revVerified P st.pred o)
    (i : ℕ) (hi : i < t) (hl : i+1 < o.length) :
    o[i+1] = ((depKey P w ⟨i,hi⟩).1, some (depKey P w ⟨i,hi⟩).2) := by
  induction i with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      have h := hv.2.1
      rw [last_pred w hr, List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at h
      have he : o[1].1 = (depKey P w 0).1 := h.symm
      refine Prod.ext he ?_
      rw [ho _ (List.getElem_mem hl), he, past_key hr]
      rfl
  | succ i ih =>
    obtain ⟨u, hu, -, h⟩ := hv.2.2 (i+1) (by omega) (by omega)
    rw [ih (by omega) (by omega)] at hu
    cases Option.some.inj hu
    specialize h hl
    rw [prior_key hr i hi, List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at h
    refine Prod.ext h.symm ?_
    rw [ho _ (List.getElem_mem hl), ← h, past_key hr]

theorem key_step (w : Word d t) (j : Fin t) (i : ℕ) (hi : i < (stepHist t w j).1) :
    depKey P (stepHist t w j).2 ⟨i,hi⟩ =
      depKey P w ⟨i+j.val+1, by have := stepHist_fst t w j; omega⟩ := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · rfl
    · exact ih (Fin.tail w) j hi

end Walk
private theorem both_ifs {p : Prop} {i j : Decidable p} {a b : ℕ} :
    @ite ℕ p i a b = @ite ℕ p j a b := by
  cases Subsingleton.elim i j
  rfl

open Classical in
private theorem dummy {P : DirectedProblem V d} {H B Q r : ℕ} {κ c : ℚ} {w : Word d t}
    {D : Fin t → Fin (readTable P H κ c B Q r).k → List V} {st : WalkState V} {j : Fin t}
    (hj : j.val = 0) (hr : P.run (stepHist t w j).2 = some st) :
    revHitDummy P H κ c B Q r w D =
      let i := rdDumRevIdx P H κ c B Q r
      let o := P.report (stepHist t w j).2 (D j) i
      if revVerified P (some st.cur) (patchReport st.pred st.cur (w j) o) then o.length - 1 else 0 := by
  classical
  cases t with
  | zero => exact j.elim0
  | succ t =>
    have hj' : j = 0 := Fin.ext hj
    subst j
    rw [revHitDummy, hr]
    simp [DirectedProblem.report]
    exact both_ifs


structure Sample (p : Par) (x : Instc d) where
  w : Word d x.t
  live : x.P.live w
  D : Fin x.t → Fin (Table p x).k → List x.V
  j : Fin x.t
  st : WalkState x.V
  run : x.P.run (stepHist x.t w j).2 = some st

variable {p : Par} {x : Instc d} (s : Sample p x) {τ : Fin (x.t+1)}

def Sample.view (τ : Fin (x.t+1)) :=
  reverseView p x s.st.pred s.st.cur (s.w s.j)
    (x.P.report (stepHist x.t s.w s.j).2 (s.D s.j)) τ

abbrev hits (p : Par) (x : Instc d) :=
  revHits (t := x.t) x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁

theorem Sample.hit_eq (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) :
    (hits p x s.w s.D τ).val = hit p x (s.view τ) := by
  classical
  by_cases hτ : τ.val < x.t
  · have hj' : Fin.rev ⟨τ.val, hτ⟩ = s.j := by simpa [depart, hτ] using hj
    dsimp only [hits, revHits, hit, view, reverseView]
    rw [dif_pos hτ, hj', revHitBase, s.run, if_pos hτ]
    simp [DirectedProblem.report]
    exact congrArg (fun v => min v _) both_ifs
  · have hj' : s.j.val = 0 := by rw [← hj]; simp [depart, hτ]
    dsimp only [hits, revHits, hit, view, reverseView]
    rw [dif_neg hτ, dummy hj' s.run, if_neg hτ]
    simp only [patchReport,List.length_map]
    exact congrArg (fun v => min v _) both_ifs

theorem Sample.slot_eq (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) :
    (s.view τ).current.map (fun ℓ => ℓ.1 ℓ.2) = slotChron s.w τ := by
  rw [view,reverseView,slotChron,← hj]
  by_cases hτ : τ.val < x.t <;> simp [depart,hτ,letterAt]

def hist (w : Word d t) (τ : Fin (t+1)) : Σ n, Word d n :=
  if h : τ.val < t then stepHist t w (Fin.rev ⟨τ.val,h⟩) else ⟨t,w⟩

def now (dir : Bool) (w : Word d t) (τ : Fin (t+1)) : Option (Letter d) :=
  if h : τ.val < t then if dir then none else some (letterAt w ⟨τ,h⟩) else none

theorem row_hist (dir : Bool) (τ : Fin (x.t+1)) (w : Word d x.t) (r : TrialReport x.V d) :
    row x dir τ r w = observe x (hist w τ).2 (now dir w τ) r := by
  unfold hist
  by_cases h : τ.val < x.t
  · rw [dif_pos h]; simp [row,now,letterAt,h]
  · rw [dif_neg h]; simp [row,now,h]

private theorem last_ext {w : Word d t} {j : Fin t} (hj : j.val = 0) :
    ∀ (P : DirectedProblem V d) (st : WalkState V), P.run w = some st →
      P.run (ext (stepHist t w j).2 (w j)) = some st ∧
      ∀ v, P.pastType (ext (stepHist t w j).2 (w j)) v = P.pastType w v := by
  cases t with
  | zero => exact j.elim0
  | succ t =>
    have hj' : j = 0 := Fin.ext hj
    subst j
    rw [stepHist_zero]
    dsimp only
    rw [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w]
    exact fun _ _ hr => ⟨hr,fun _ => rfl⟩

theorem Sample.read (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) (dir : Bool) :
    ∃ v, x.P.run (hist s.w τ).2 = some v ∧ v.cur = (s.view τ).site ∧
      v.pred = (s.view τ).pre ∧
      now dir s.w τ = (if dir then none else (s.view τ).current) ∧
      ∀ e ∈ (s.view τ).past, e.2 = x.P.pastType (hist s.w τ).2 e.1 := by
  by_cases hτ : τ.val < x.t
  · have hj' : Fin.rev ⟨τ.val, hτ⟩ = s.j := by simpa [depart, hτ] using hj
    rw [hist,dif_pos hτ,hj']
    simp only [now,letterAt,view,reverseView,dif_pos hτ,if_pos hτ,hj']
    refine ⟨s.st,s.run,rfl,rfl,trivial,?_⟩
    intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    rfl
  · have hj' : s.j.val = 0 := by rw [← hj]; simp [depart,hτ]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp s.live
    obtain ⟨he,hp⟩ := last_ext hj' x.P v hv
    have hu := AH.N.revLab_law_dummyTarget x.P _ s.run _ he
    have hpred : v.pred = some s.st.cur := by
      rw [x.P.run_ext,s.run] at he
      obtain ⟨_,_,_,eq⟩ := x.P.step_eq_some (by exact he : x.P.step s.st (s.w s.j) = some v)
      rw [eq]
    have patch := (dummyTable_live x.P (Table p x) _ s.run _ he).2.2 (s.D s.j)
    rw [hist,dif_neg hτ]
    simp only [now,view,reverseView,dif_neg hτ,if_neg hτ,hu,Option.getD_some]
    refine ⟨v,hv,rfl,hpred,by simp,?_⟩
    intro e he'
    rw [show patchReport _ _ _ _ = _ from congrFun patch
      (rdDumRevIdx x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁)] at he'
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he'
    exact hp z

theorem Sample.row_eq (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) (dir : Bool) (b : ℕ) :
    let g := s.view τ
    let a := window x dir b g
    row x dir τ a.2.2.2 s.w = some a := by
  obtain ⟨v,hv,hu,hp,hc,he⟩ := s.read ht hj dir
  let r := (window x dir b (s.view τ)).2.2.2
  have hr : r.map (fun e => (e.1,x.P.pastType (hist s.w τ).2 e.1)) = r := by
    refine (List.map_congr_left (g := id) fun e h => ?_).trans (List.map_id _)
    have hm : e ∈ (s.view τ).past := by
      simp only [r,window] at h
      split at h
      · contradiction
      · exact List.mem_of_mem_take h
    exact Prod.ext rfl (he e hm).symm
  dsimp only
  rw [row_hist,observe,hv,Option.map_some,hu,hp,hc,hr]
  rfl

theorem Sample.lookup_eq (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) (dir : Bool) (b : ℕ) :
    let g := s.view τ
    let a := window x dir b g
    ∃ u, lookup x dir b g = some u ∧ x.P.live u ∧ row x dir τ a.2.2.2 u = some a := by
  classical
  have hc : (s.view τ).clock = τ := by unfold Sample.view reverseView; split <;> rfl
  dsimp only [lookup]
  rw [hc]
  cases hfind : (D11.liveWords x).find? _ with
  | none =>
    have hm : s.w ∈ D11.liveWords x := by simp [D11.liveWords,s.live]
    exact False.elim (List.find?_eq_none.mp hfind s.w hm
      (decide_eq_true (s.row_eq ht hj dir b)))
  | some u =>
    have hm := List.mem_of_find?_eq_some hfind
    have he := List.find?_some hfind
    exact ⟨u,rfl,by simpa [D11.liveWords] using hm,of_decide_eq_true he⟩

theorem hist_length (w : Word d t) (τ : Fin (t+1)) : (hist w τ).1 = τ.val := by
  unfold hist
  split
  · rw [stepHist_fst]
    simp only [Fin.rev]
    omega
  · dsimp; omega

theorem hist_key (w : Word d t) (τ : Fin (t+1)) (k : Fin t) (hk : k.val < τ.val) :
    depKey P (hist w τ).2 ⟨τ.val-k.val-1,by rw [hist_length]; omega⟩ = depKey P w k.rev := by
  suffices ∀ hi : τ.val-k.val-1 < (hist w τ).1,
      depKey P (hist w τ).2 ⟨τ.val-k.val-1,hi⟩ = depKey P w k.rev from this (by rw [hist_length]; omega)
  unfold hist
  by_cases h : τ.val < t
  · rw [dif_pos h]
    intro hi
    rw [key_step]
    congr 1
    apply Fin.ext
    simp only [Fin.rev]
    omega
  · rw [dif_neg h]
    intro hi
    congr 1
    apply Fin.ext
    simp only [Fin.rev]
    omega

theorem verified_take {r : TrialReport V d} {pre : Option V} {b : ℕ}
    (hv : revVerified P pre r) (hb : 0 < b) (hl : b < r.length) :
    revVerified P pre (r.take (b+1)) := by
  refine ⟨by rw [List.length_take]; omega, by rw [List.getElem?_take_of_lt (by omega : 1 < b+1)]; exact hv.2.1, ?_⟩
  intro j hj hj'
  rw [List.length_take] at hj
  obtain ⟨u,hu,hs,hp⟩ := hv.2.2 j (by omega) hj'
  refine ⟨u,by simpa only [List.getElem_take] using hu,?_,?_⟩
  · rw [List.getElem_take,List.getElem?_take_of_lt (by omega : j-1 < b+1)]
    exact hs
  · intro h
    rw [List.length_take] at h
    rw [List.getElem?_take_of_lt (by omega : j+1 < b+1)]
    exact hp (by omega)

/-- All information common to two completions. -/
structure Agree (x : Instc d) (dir : Bool) (b : ℕ) (τ : Fin (x.t+1))
    (w u : Word d x.t) : Prop where
  left : x.P.live w
  right : x.P.live u
  arrival : ∃ v v', x.P.run (hist w τ).2 = some v ∧ x.P.run (hist u τ).2 = some v' ∧
    v.cur = v'.cur ∧ v.pred = v'.pred
  current : now dir w τ = now dir u τ
  keys : ∀ k : Fin x.t, k.val < τ.val → τ.val ≤ k.val+b →
    depKey x.P w k.rev = depKey x.P u k.rev

private theorem unpack {dir : Bool} {w : Word d x.t} {a : Window x}
    (hr : row x dir τ a.2.2.2 w = some a) :
    ∃ v, x.P.run (hist w τ).2 = some v ∧ v.cur = a.1 ∧ v.pred = a.2.1 ∧
      now dir w τ = a.2.2.1 ∧ ∀ e ∈ a.2.2.2, e.2 = x.P.pastType (hist w τ).2 e.1 := by
  rw [row_hist,observe] at hr
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hr
  refine ⟨v,hv,congrArg Prod.fst he,congrArg (·.2.1) he,congrArg (·.2.2.1) he,?_⟩
  intro e hm
  have hr' := congrArg (·.2.2.2) he
  rw [← hr'] at hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  rfl

theorem Sample.completion (ht : 1 ≤ x.t) (hj : depart ht τ = s.j) (dir : Bool) (b : ℕ)
    (hb : b = 0 ∨ hit p x (s.view τ) = b) :
    ∃ u, lookup x dir b (s.view τ) = some u ∧ Agree x dir b τ s.w u := by
  let g := s.view τ
  let a := window x dir b g
  obtain ⟨u,hu,hl,hrow⟩ := s.lookup_eq ht hj dir b
  obtain ⟨v,hv,vc,vp,hc,ve⟩ := unpack (a := a) (s.row_eq ht hj dir b)
  obtain ⟨z,hz,zc,zp,hd,ze⟩ := unpack (a := a) hrow
  refine ⟨u,hu,s.live,hl,⟨v,z,hv,hz,vc.trans zc.symm,vp.trans zp.symm⟩,hc.trans hd.symm,?_⟩
  intro k hk hk'
  have hpos : 0 < b := by omega
  have hb' : hit p x g = b := hb.resolve_left (by omega)
  unfold hit at hb'
  split at hb'
  · rename_i hpass
    have hb'' : b < g.past.length := by omega
    have hr : a.2.2.2 = g.past.take (b+1) := if_neg (by omega)
    have hlen : τ.val-k.val-1+1 < a.2.2.2.length := by rw [hr,List.length_take]; omega
    have hvv : revVerified x.P a.2.1 a.2.2.2 := by
      rw [hr]
      exact verified_take hpass hpos hb''
    have key₁ := verified_key hv ve (vp.symm ▸ hvv : revVerified x.P v.pred a.2.2.2)
      (τ.val-k.val-1) (by rw [hist_length]; omega) hlen
    have key₂ := verified_key hz ze (zp.symm ▸ hvv : revVerified x.P z.pred a.2.2.2)
      (τ.val-k.val-1) (by rw [hist_length]; omega) hlen
    rw [hist_key s.w τ k hk] at key₁
    rw [hist_key u τ k hk] at key₂
    have he := key₁.symm.trans key₂
    have hf := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    exact Prod.ext hf (Option.some.inj hg)
  · omega

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Chronological geometry of the recovered suffix -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 D12
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {d m t : ℕ} {x : Instc d} {w u : Word d x.t}
    {b : ℕ} {dir : Bool} {τ : Fin (x.t+1)}

-- The prefix alignment is the stepHist_wpre induction of SCInterpN_i6_marks.
private theorem stepHist_wpre : ∀ {t : ℕ} (w : Word d t) (q : Fin t),
    ∃ hq : (stepHist t w q).1 ≤ t, (stepHist t w q).1 = t - 1 - (q : ℕ) ∧
      (stepHist t w q).2 = SCB25.wordPref w (stepHist t w q).1 hq
  | 0, _, q => q.elim0
  | t + 1, w, q => by
    refine Fin.cases ?_ (fun q' => ?_) q
    · simp only [stepHist_zero]
      refine ⟨Nat.le_succ t, by simp, ?_⟩
      funext z; dsimp only [SCB25.wordPref, Fin.tail]
      congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    · obtain ⟨hq, hlen, heq⟩ := stepHist_wpre (Fin.tail w) q'
      simp only [stepHist_succ]
      refine ⟨Nat.le_succ_of_le hq, by simp [hlen]; omega, ?_⟩
      rw [heq]
      funext z; dsimp only [SCB25.wordPref, Fin.tail]
      congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

theorem hist_pref (w : Word d t) (τ : Fin (t+1)) :
    hist w τ = ⟨τ.val,SCB25.wordPref w τ.val (by omega)⟩ := by
  unfold hist
  split
  · rename_i ht
    obtain ⟨hq,hlen,heq⟩ := stepHist_wpre w (Fin.rev ⟨τ.val,ht⟩)
    rw [Fin.val_rev] at hlen
    generalize stepHist t w (Fin.rev ⟨τ.val,ht⟩) = r at hq hlen heq ⊢
    rcases r with ⟨n,v⟩
    dsimp only at hlen heq
    have hn : n = τ.val := by omega
    subst hn
    rw [heq]
  · have h : τ.val = t := by omega
    rcases τ with ⟨n,hn⟩
    change n = t at h
    subst n
    rw [SCB25.wordPref_self]

theorem live_bare {w : Word d x.t} (hw : x.P.live w) : (x.P.bareRun w).isSome := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨s,hs,_⟩ := x.P.live_bare w v hv
  exact Option.isSome_iff_exists.mpr ⟨s,hs⟩

theorem trace_vertex (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) :
    trace x w j = some (D6.vertex x w j) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp
    (SCStatic.Tr.bareRun_wpre_isSome x.P w (live_bare hw) j hj)
  change x.P.bareRun (SCB25.wordPref w j hj) = some v at hv
  simp only [trace,D6.vertex,SCB25.bareVtx,dif_pos hj,hv,Option.map_some]

theorem arrival_data {v : WalkState x.V} (hr : x.P.run (hist w τ).2 = some v) :
    D6.vertex x w τ = v.cur ∧ D6.previous x w τ = v.pred := by
  rw [hist_pref] at hr
  obtain ⟨s,hs,hc,hp,_⟩ := x.P.live_bare _ v hr
  have ht : τ.val ≤ x.t := by omega
  change x.P.bareRun (SCB25.wordPref w τ ht) = some s at hs
  refine ⟨by simp [D6.vertex,SCB25.bareVtx,ht,hs,hc],?_⟩
  rw [← hp]
  rcases τ with ⟨j,hj⟩
  cases j with
  | zero =>
    simp [DirectedProblem.bareRun] at hs
    subst s
    rfl
  | succ j =>
    change x.P.bareRun (SCB25.wordPref w (j+1) ht) = some s at hs
    rw [SCB25.wordPref_succ,x.P.bareRun_ext] at hs
    obtain ⟨z,hz,hstep⟩ := Option.bind_eq_some_iff.mp hs
    unfold DirectedProblem.bareStep at hstep
    split at hstep
    · contradiction
    split at hstep
    · cases Option.some.inj hstep
      simp [D6.previous,D6.vertex,SCB25.bareVtx,show j ≤ x.t by omega,hz]
    · contradiction

theorem key_data (hw : x.P.live w) (k : Fin x.t) :
    depKey x.P w k.rev = (D6.vertex x w k.val,D6.previous x w k.val,letterAt w k) := by
  obtain ⟨v,_,hv,_⟩ := AH.N.revLab_law_live_step x.P w hw k.rev
  have h : x.P.run (hist w k.castSucc).2 = some v := by
    rw [hist,dif_pos (show k.castSucc.val < x.t from k.isLt)]
    exact hv
  obtain ⟨hc,hp⟩ := arrival_data h
  change D6.vertex x w k.val = v.cur at hc
  change D6.previous x w k.val = v.pred at hp
  simp only [depKey,hv,hc,hp,letterAt]

theorem next_vertex (hw : x.P.live w) (k : Fin x.t) :
    x.P.slots (D6.vertex x w k.val) (D6.previous x w k.val)
      ((letterAt w k).1 (letterAt w k).2) = some (D6.vertex x w (k.val+1)) := by
  obtain ⟨v,_,hv,_⟩ := AH.N.revLab_law_live_step x.P w hw k.rev
  have h : x.P.run (hist w k.castSucc).2 = some v := by
    rw [hist,dif_pos (show k.castSucc.val < x.t from k.isLt)]
    exact hv
  obtain ⟨hc,hp⟩ := arrival_data h
  rw [hist_pref] at h
  obtain ⟨s,hs,sc,sp,_⟩ := x.P.live_bare _ v h
  change x.P.bareRun (SCB25.wordPref w k.val k.isLt.le) = some s at hs
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp
    (SCStatic.Tr.bareRun_wpre_isSome x.P w (live_bare hw) (k.val+1) k.isLt)
  change x.P.bareRun (SCB25.wordPref w (k.val+1) k.isLt) = some z at hz
  have he : D6.vertex x w (k.val+1) = z.cur := by
    rw [D6.vertex,SCB25.bareVtx,dif_pos (show k.val+1 ≤ x.t from k.isLt),hz]
  change D6.vertex x w k.val = v.cur at hc
  change D6.previous x w k.val = v.pred at hp
  rw [he,hc,hp,← sc,← sp]
  rw [SCB25.wordPref_succ,x.P.bareRun_ext,hs,Option.bind_some] at hz
  unfold DirectedProblem.bareStep at hz
  split at hz
  · contradiction
  split at hz
  · cases Option.some.inj hz
    assumption
  · contradiction

theorem Agree.at_time (h : Agree x dir b τ w u) :
    D6.vertex x w τ = D6.vertex x u τ ∧ D6.previous x w τ = D6.previous x u τ := by
  obtain ⟨v,z,hv,hz,hc,hp⟩ := h.arrival
  rw [(arrival_data hv).1,(arrival_data hz).1,(arrival_data hv).2,(arrival_data hz).2,hc,hp]
  exact ⟨rfl,rfl⟩

theorem Agree.key (h : Agree x dir b τ w u) (k : Fin x.t)
    (ha : τ.val ≤ k.val+b) (he : k.val ≤ τ.val) (hd : dir = true → k.val < τ.val) :
    depKey x.P w k.rev = depKey x.P u k.rev := by
  rcases lt_or_eq_of_le he with he | he
  · exact h.keys k he ha
  have hf : dir = false := by cases dir <;> simp_all
  have hc := h.current
  have ht : τ.val < x.t := by omega
  have hn : (⟨τ.val,ht⟩ : Fin x.t) = k := Fin.ext he.symm
  simp only [now,dif_pos ht,hf,Bool.false_eq_true,if_false,Option.some.injEq,hn] at hc
  rw [key_data h.left,key_data h.right,hc,he,h.at_time.1,h.at_time.2]

theorem Agree.data (h : Agree x dir b τ w u) {j : ℕ} (ha : τ.val ≤ j+b) (he : j ≤ τ.val) :
    D6.vertex x w j = D6.vertex x u j ∧ D6.previous x w j = D6.previous x u j := by
  rcases lt_or_eq_of_le he with he | rfl
  · have hk := h.keys ⟨j,by omega⟩ he ha
    rw [key_data h.left,key_data h.right,Prod.mk.injEq,Prod.mk.injEq] at hk
    exact ⟨hk.1,hk.2.1⟩
  · exact h.at_time

theorem Agree.vertex (h : Agree x dir b τ w u) {j : ℕ}
    (ha : τ.val ≤ j+b+1) (he : j ≤ τ.val) : D6.vertex x w j = D6.vertex x u j := by
  by_cases hj : τ.val ≤ j+b
  · exact (h.data hj he).1
  have hp := (h.data (j := j+1) (by omega) (by omega)).2
  simpa [D6.previous] using hp

theorem Agree.letter (h : Agree x dir b τ w u) (k : Fin x.t)
    (ha : τ.val ≤ k.val+b) (he : k.val ≤ τ.val) (hd : dir = true → k.val < τ.val) :
    letterAt w k = letterAt u k := by
  unfold letterAt
  rw [← depKey_letter x.P w,← depKey_letter x.P u,h.key k ha he hd]

theorem Agree.slot (h : Agree x dir b τ w u) {j : ℕ} (ha : τ.val ≤ j+b) (he : j ≤ τ.val)
    (hd : dir = true → j < τ.val) : slotChron w j = slotChron u j := by
  by_cases hj : j < x.t
  · rw [slotChron,slotChron,dif_pos hj,dif_pos hj,h.letter ⟨j,hj⟩ ha he hd]
  · simp [slotChron,hj]

theorem Agree.outer (h : Agree x false b τ w u) {j : ℕ}
    (ha : τ.val ≤ j+b+1) (he : j ≤ τ.val+1) : D6.vertex x w j = D6.vertex x u j := by
  by_cases hj : j ≤ τ.val
  · exact h.vertex ha hj
  have hj' : j = τ.val+1 := by omega
  by_cases ht : τ.val < x.t
  · subst j
    let k : Fin x.t := ⟨τ.val,ht⟩
    have hs := next_vertex h.left k
    have hs' := next_vertex h.right k
    have hl := h.letter k (by simp [k]) le_rfl (by simp)
    dsimp only [k] at hs hs' hl
    rw [h.at_time.1,h.at_time.2,hl,hs'] at hs
    exact Option.some.inj hs.symm
  · simp [D6.vertex,SCB25.bareVtx,show ¬j ≤ x.t by omega]

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Physical forecasts on a recovered interval

A directional baseline uses only the incoming dart. For a side row,
restrict both the counterpart sum and the two outer pins to its own
window before comparing the level tests. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SCLevels ConcreteD
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d m t : ℕ} (x : Instc d) {w w' : Word d x.t}
private theorem dir_baseline (hd : 2 ≤ d) (L : Plan d) (η : D6.Draw x)
    (j : Fin (x.t+1)) (k : Fin d)
    (hv : D6.vertex x w j = D6.vertex x w' j)
    (hp : D6.vertex x w (j.val-1) = D6.vertex x w' (j.val-1)) :
    D6.baseline x w L η (.inr (j,k)) = D6.baseline x w' L η (.inr (j,k)) := by
  let i : D6.Index d x.t := .inr (j,k)
  have hi : D6.physical x w i = some (j.val,k) := rfl
  have hi' : D6.physical x w' i = some (j.val,k) := rfl
  have hr : D4.slotRoot x w j k = D4.slotRoot x w' j k := by
    unfold D6.vertex at hv hp
    simp only [D4.slotRoot, hv, hp]
  have hw : D6.weight x w i (some (j.val,k)) = D6.weight x w' i (some (j.val,k)) := by
    simp only [D6.weight, i, hr]
  have hc : D6.cut x w i (some (j.val,k)) = D6.cut x w' i (some (j.val,k)) := by
    simp only [D6.cut, hw, hv, hr]
    simp only [i, D6.tree, hv, hr]
  have he : D6.previous x w j = D6.previous x w' j := by
    simp only [D6.previous, hp]
  have hm : D6.promote x w η.status (some (j.val,k)) =
      D6.promote x w' η.status (some (j.val,k)) := by
    simp only [D6.promote, hv, he]
  have ht : D6.testAt x w hd (D6.physical x w) η.status i (bv η.redraw) =
      D6.testAt x w' hd (D6.physical x w') η.status i (bv η.redraw) := by
    funext r
    simp only [D6.testAt, rowS, LvRows.apre, D6.frame, hi, hi', D6.site, hc, hm,
      if_true, Option.map_some, Option.getD_some, hv, he]
  have hf : D6.first x w hd (D6.physical x w) η.status i (bv η.redraw) =
      D6.first x w' hd (D6.physical x w') η.status i (bv η.redraw) := by
    simp only [D6.first, ht, LvRows.R, D6.frame, hi, hi', hw]
  change D6.baseline x w L η i = D6.baseline x w' L η i
  have hj (u : Word d x.t) : D6.explicitJ x (D6.actual x u L η.status) i = false := rfl
  simp only [D6.baseline, hj, Bool.false_eq_true, ↓reduceIte]
  simp only [D6.atDepth, D6.actual, D6.represent, ellC, dif_pos hd, hf, rowT, LvRows.R,
    LvRows.apre, D6.frame, hi, hi', hw, hc, hm, if_true, Option.map_some,
    Option.getD_some, D6.direct, hv, hr]

variable {x} {u : Word d x.t} {p : Par} {τ : Fin (x.t+1)} {b : ℕ}

theorem root_congr {j : ℕ} (hv : D6.vertex x w j = D6.vertex x u j)
    (hp : D6.vertex x w (j-1) = D6.vertex x u (j-1)) :
    D4.slotRoot x w j = D4.slotRoot x u j := by
  unfold D6.vertex at hv hp
  funext k
  simp only [D4.slotRoot,hv,hp]

theorem Agree.bs (hd : 2 ≤ d) {dir : Bool} (h : Agree x dir b τ w u)
    (L : Plan d) (η : Ω L p x) (k : Fin d) :
    CA1V2J.bs L p x w η τ k = CA1V2J.bs L p x u η τ k := by
  unfold CA1V2J.bs D6.Bsl
  rw [dif_pos τ.isLt,dif_pos τ.isLt]
  exact congrArg Complex.ofReal (dir_baseline x hd L _ τ k h.at_time.1
    (h.vertex (by omega) (by omega)))

theorem Agree.trace (h : Agree x false b τ w u) {j : ℕ}
    (ha : τ.val ≤ j+b+1) (he : j ≤ τ.val+1) :
    CA1V2J.trace x w j = CA1V2J.trace x u j := by
  by_cases ht : j ≤ x.t
  · rw [trace_vertex h.left ht,trace_vertex h.right ht,h.outer ha he]
  · simp [CA1V2J.trace,ht]

theorem Agree.sides (h : Agree x false b τ w u) {j : ℕ}
    (ha : τ.val ≤ j+b) (he : j ≤ τ.val) : D6.sides x w j = D6.sides x u j := by
  have hr := root_congr (h.data ha he).1 (h.vertex (j := j-1) (by omega) (by omega))
  have hs := h.slot ha he (by simp)
  ext k
  simp only [D6.sides,mem_filter,D6.realSide,D6.departure,hr,hs,(h.data ha he).2,
    h.trace (j := j) (by omega) (by omega),h.trace (j := j+1) (by omega) (by omega)]

section Side
variable (h : Agree x false b τ w u) (i : D6.Index d x.t)
    (ha : τ.val ≤ i.st+b) (he : i.st+i.len ≤ τ.val+1)
include h ha he

private theorem comparisons (a : D6.Label d) (hl : i.st ≤ a.1) (hh : a.1 < i.st+i.len) :
    D6.comparisons x w i a = D6.comparisons x u i a := by
  have tree (c : D6.Label d) (hc : i.st ≤ c.1) (hc' : c.1 < i.st+i.len) :
      D6.tree x w c = D6.tree x u c := by
    have hv := h.vertex (j := c.1) (by omega) (by omega)
    have hr := root_congr hv (h.vertex (j := c.1-1) (by omega) (by omega))
    simp only [D6.tree,hv,hr]
  have hp : D6.protect x w i = D6.protect x u i := by
    apply Finset.image_congr
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
    exact h.outer (by omega) (by omega)
  have hc : D6.counterparts x w i a = D6.counterparts x u i a := by
    unfold D6.counterparts
    apply congrArg (fun s : Finset (D6.Label d) => s.erase a)
    refine Finset.filter_congr fun c hm => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_product.mp hm).1
    rw [h.sides (j := c.1) (by omega) (by omega)]
  funext z
  simp only [D6.comparisons,tree a hl hh,hc,hp]
  refine congrArg (· + _) (sum_congr rfl fun c hm => ?_)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp (mem_erase.mp hm).2).1).1
  rw [tree c h₁ h₂]

private theorem baseline (hd : 2 ≤ d) (L : Plan d) (η : D6.Draw x) (hi : 0 < i.len) :
    D6.baseline x w L η i = D6.baseline x u L η i := by
  have hcmp := comparisons h i ha he
  cases i with
  | inr q => exact False.elim (lt_irrefl 0 hi)
  | inl z =>
    let i : D6.Index d x.t := .inl z
    change τ.val ≤ i.st+b at ha
    change i.st+i.len ≤ τ.val+1 at he
    have hp : D6.physical x w i = D6.physical x u i := by
      change D6.request x w z = D6.request x u z
      unfold D6.request
      dsimp only
      split
      · rename_i hz
        have hh : z.1.val+z.2.2.1.val < i.st+i.len := Nat.add_lt_add_left hz.2.1 _
        have hl : i.st ≤ z.1.val+z.2.2.1.val := Nat.le_add_right _ _
        rw [h.sides (j := z.1.val+z.2.2.1.val) (by omega) (by omega)]
      · rfl
    have flat (rp : D6.Rep x) : D6.explicitJ x rp i = rp.flat i := rfl
    cases hpu : D6.physical x u i with
    | none =>
      have hpw := hp.trans hpu
      change D6.baseline x w L η i = D6.baseline x u L η i
      simp only [D6.baseline,D6.atDepth,hpw,hpu,ite_self]
    | some a =>
      have hpw := hp.trans hpu
      have hloc : i.st ≤ a.1 ∧ a.1 < i.st+i.len := by
        change D6.request x u z = some a at hpu
        unfold D6.request at hpu
        dsimp only at hpu
        split at hpu
        · rename_i hz
          obtain ⟨k,_,hk⟩ := Option.bind_eq_some_iff.mp hpu
          split at hk
          · cases Option.some.inj hk
            exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hz.2.1 _⟩
          · contradiction
        · contradiction
      have hv := h.vertex (j := a.1) (by omega) (by omega)
      have hr := root_congr hv (h.vertex (j := a.1-1) (by omega) (by omega))
      have hc : D6.comparisons x w i a = D6.comparisons x u i a := hcmp a hloc.1 hloc.2
      have hw : D6.weight x w i (some a) = D6.weight x u i (some a) := by
        simp only [D6.weight,hr,D6.markSum,D6.tree,hv,hc]
      have hcut : D6.cut x w i (some a) = D6.cut x u i (some a) := by
        simp only [D6.cut,hw,D6.tree,hv,hr,D6.marked,hc]
      have hpr := (h.data (j := a.1) (by omega) (by omega)).2
      have hm : D6.promote x w η.status (some a) = D6.promote x u η.status (some a) := by
        simp only [D6.promote,hv,hpr]
      have ht : D6.testAt x w hd (D6.physical x w) η.status i (bv η.redraw) =
          D6.testAt x u hd (D6.physical x u) η.status i (bv η.redraw) := by
        funext r
        simp only [D6.testAt,rowS,LvRows.apre,D6.frame,hpw,hpu,D6.site,hcut,hm,
          if_true,Option.map_some,Option.getD_some,hv,hpr]
      have hf : D6.first x w hd (D6.physical x w) η.status i (bv η.redraw) =
          D6.first x u hd (D6.physical x u) η.status i (bv η.redraw) := by
        simp only [D6.first,ht,LvRows.R,D6.frame,hpw,hpu,hw]
      have hsh : D6.short x w L i (some a) = D6.short x u L i (some a) := by
        simp only [i,D6.short,D4.depth,hr]
        rfl
      change D6.baseline x w L η i = D6.baseline x u L η i
      simp only [D6.baseline,flat,RowRep.flat,D6.atDepth,D6.actual,D6.represent,ellC,
        dif_pos hd,hf,rowT,LvRows.R,LvRows.apre,D6.frame,hpw,hpu,hw,hcut,hm,if_true,
        Option.map_some,Option.getD_some,D6.direct,hv,hr,hsh]

end Side

theorem Agree.fore (hd : 2 ≤ d) (L : Plan d) (η : Ω L p x) (n : Name L p x)
    (hc : (iv L p x n).cls = false)
    (h : Agree x false ((iv L p x n).len-1) (procTime (iv L p x n)) w u) :
    CA1V2J.fore L p x w η n = CA1V2J.fore L p x u η n := by
  have hs : D9.side L p x w η n = D9.side L p x u η n := by
    funext role leaf
    unfold D9.side
    dsimp only
    split
    · rfl
    · rename_i i _
      split
      · rename_i hi
        have ht : (procTime (iv L p x n)).val = (iv L p x n).start.val +
            (iv L p x n).len - 1 := by simp [procTime,hc]
        have hp := (iv L p x n).len_pos
        obtain ⟨_,hpos,h₁,h₂⟩ := hi
        rw [baseline h i (by omega) (by omega) hd L _ hpos]
      · rfl
  have hb := h.bs hd L η
  unfold CA1V2J.bs at hb
  simp only [CA1V2J.fore,hs,hb]

end CritFPTAS.CA1V2J.P23
end

/-! # P23. The static U4 row stops at its next mark -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SCLevels ConcreteD SC.Phi Probe2Layout SC.Phi.K4
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {n d m : ℕ}

private theorem depth_mem {L B g k : ℕ} {ω : ℝ} (hω : 0 ≤ ω)
    (hk : k < la L (lamK ω g B)) : k+2 ≤ g := by
  by_cases hL : 1 ≤ L
  · by_cases hl : 1 ≤ lamK ω g B
    · have ha := (la_spec hL hl).1
      have hb : (k : ℝ) + 1 ≤ la L (lamK ω g B) := by exact_mod_cast hk
      have hu : (k : ℝ) + 2 ≤ g := by
        have h₁ := ha.trans (show lamK ω g B ≤ g by
          unfold lamK
          nlinarith [mul_nonneg hω (Nat.cast_nonneg (α := ℝ) g), Nat.cast_nonneg (α := ℝ) B])
        linarith
      exact_mod_cast hu
    · have hz := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_ge hl)) (Nat.cast_nonneg (α := ℝ) L))
      simp [la,hz] at hk
  · simp [la,show L = 0 by omega] at hk

theorem static_U (L b B g : ℕ) (ω : ℝ) (hω : 0 ≤ ω) (T : PTree n)
    (J J' : ℕ → Fin (n+1)) (st : SC.Proj.Pos n → Bool) (u : Bool) (σ : SC.Proj.Pos n → Bool)
    (hJ : ∀ k, k+2 ≤ g → J k = J' k) :
    SCShort.z4UOrig L b B ω g T J st u σ = SCShort.z4UOrig L b B ω g T J' st u σ := by
  let a := la L (lamK ω g B)
  have hp (i : ℕ) (hi : i ≤ a) : chainPath J i = chainPath J' i := by
    apply List.map_congr_left
    exact fun k hk => hJ k (depth_mem hω (lt_of_lt_of_le (List.mem_range.mp hk) hi))
  have hm (k : ℕ) (hk : k ≤ a / L) : k*L ≤ a :=
    (Nat.mul_le_mul_right L hk).trans (Nat.div_mul_le_self _ _)
  have hr : (∃ k ≤ a / L, notRegAt L b T J k) ↔ ∃ k ≤ a / L, notRegAt L b T J' k := by
    exact exists_congr fun k => and_congr_right fun hk => by
      simp only [notRegAt,hp _ (hm k hk)]
  have he : (∃ j ≤ a, exitsAt T J j) ↔ ∃ j ≤ a, exitsAt T J' j := by
    exact exists_congr fun j => and_congr_right fun hj => by simp only [exitsAt,hp j hj]
  have hc : k4case2 L b B ω g T J (fun _ => False) =
      k4case2 L b B ω g T J' (fun _ => False) := by
    unfold k4case2
    dsimp only
    unfold a at hr he
    have hiff := or_congr hr he
    split_ifs <;> first
      | rfl
      | (rename_i _ hy hn _; exact (hn (hiff.mp hy)).elim)
      | (rename_i _ hn _ hy; exact (hn (hiff.mpr hy)).elim)
  have heq : SC.Proj.k4a L B ω g J = SC.Proj.k4a L B ω g J' := hp a le_rfl
  simp only [SCShort.z4UOrig,SC.Proj.k4U,hc,heq]

variable {x : Instc d} {w u : Word d x.t}

structure Link (x : Instc d) (w u : Word d x.t) (j g : ℕ) : Prop where
  here : D6.vertex x w j = D6.vertex x u j
  prev : D6.vertex x w (j-1) = D6.vertex x u (j-1)
  chain : ∀ k, k+2 ≤ g → D6.vertex x w (j+2+k) = D6.vertex x u (j+2+k)

variable (L : Plan d) (p : Par) (η : Ω L p x) {j : Fin (x.t+1)} {g : ℕ}
    (h : Link x w u j g) (s : Fin d)

local notation "i₀" => (Sum.inr (j,s) : D6.Index d x.t)
local notation "a₀" => (some (j.val,s) : Option (D6.Label d))
local notation "G₀" => D6.Grid L p x

include h

theorem Link.weight : D6.weight x w i₀ a₀ = D6.weight x u i₀ a₀ := by
  simp only [D6.weight,root_congr h.here h.prev]

theorem Link.cut : D6.cut x w i₀ a₀ = D6.cut x u i₀ a₀ := by
  simp only [D6.cut,h.weight s,h.here,root_congr h.here h.prev,D6.tree]

theorem Link.promote (r : D6.Status x) : D6.promote x w r a₀ = D6.promote x u r a₀ := by
  simp only [D6.promote,D6.previous,h.here,h.prev]

theorem Link.first (R : ℕ) :
    D8.first L p x w η i₀ g R g = D8.first L p x u η i₀ g R g := by
  have hr (hd : 2 ≤ d) : D8.retained L p x w η hd i₀ g = D8.retained L p x u η hd i₀ g := by
    funext r
    have hp := h.promote s (D6.observed x L p η.1).status
    simp only [D8.retained,D6.actual,D6.represent,D6.physical,D6.frame,D6.site,D6.previous,
      h.here,h.prev,h.cut s,hp,rowS,LvRows.apre,Option.map_some,Option.getD_some]
  simp only [D8.first,hr]

theorem Link.chain_eq (c : SCCutsPre.Cut x.V (d-1+1)) (k : ℕ) (hk : k+1 ≤ g) :
    D8.chain c (D6.vertex x w) j k = D8.chain c (D6.vertex x u) j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [D8.chain,ih (by omega),h.chain k (by omega)]

theorem Link.atDepth (hω : 0 ≤ (G₀).omegaK4) (I : IRec2 d) (r : RowD) (hr : r.ch = .stop)
    (hg : D5.stopGap I.base r.pos = g) (n : ℕ) :
    D8.atDepth L p x w η I r i₀ n none = D8.atDepth L p x u η I r i₀ n none := by
  let D := D8.slot x w i₀ n
  let E := D8.slot x u i₀ n
  have hu : D.u = E.u := h.here
  have hc : D.c = E.c := by simp only [D,E,D8.slot,D6.physical,h.cut s]
  have hJ (k : ℕ) (hk : k+2 ≤ g) : D.J k = E.J k := by
    simp only [D,E,D8.slot,D6.physical,Option.map_some,Option.getD_some,h.cut s,
      h.chain k hk,h.chain_eq _ k (by omega)]
  have hp : D8.status L p x w η i₀ = D8.status L p x u η i₀ := by
    simp only [D8.status,D6.physical,h.promote s]
  have hlink (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c)
      (hJ : ∀ k, k+2 ≤ g → D.J k = E.J k)
      (st : D8.Dart x → Bool) (σ : Finset x.V) :
      D8.link x G₀ D none (D8.marks x D (D8.terminals x G₀ D none ∪ D8.terminals x G₀ D none) st) σ g =
      D8.link x G₀ E none (D8.marks x E (D8.terminals x G₀ E none ∪ D8.terminals x G₀ E none) st) σ g := by
    rcases D with ⟨v,c,J⟩
    rcases E with ⟨v',c',J'⟩
    dsimp only at hu hc
    subst v' c'
    exact static_U _ _ _ _ _ hω _ J J' _ _ _ hJ
  simp only [D8.atDepth,hr,hg,hp]
  exact hlink D E hu hc hJ _ _

theorem Link.before (hω : 0 ≤ (G₀).omegaK4) (I : IRec2 d) (r : RowD) (hr : r.ch = .stop)
    (ht : r.term = .static) (hg : D5.stopGap I.base r.pos = g) :
    D8.before L p x w η I r i₀ = D8.before L p x u η I r i₀ := by
  have he := h.atDepth L p η s hω I r hr hg
  have hf := h.first L p η s
  simp only [D8.before,hr,ht,SC.KID.RowSplitKind.termVal,hg,D6.actual,D6.represent,LvRows.R,
    D6.frame,D6.physical,h.weight s,hf,he]

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Local increments and the path product

Only active trial lengths are looked up. The zero length cases use the
arrival directly. The directional forecast is constant across the
name sum for a fixed slot, including in the gap-zero term. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 D12
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
local notation "M₀" => Engine.model (kit Q L p x)

def SLocal : Prop :=
  ∀ (η : Ω L p x) (Hh : D11.Priorities x m) (h : Hd L p x)
    (a : Interval p x), a.cls = false → ∀ w u,
      Agree x false (a.len-1) (procTime a) w u →
      classSum Q L p x η Hh h a u = classSum Q L p x η Hh h a w

def DLocal : Prop :=
  ∀ (η : Ω L p x) (Hh : D11.Priorities x m) (h : Hd L p x)
    (a : Interval p x), a.cls = true → ∀ k n, iv L p x n = a → kind L p x n = .D k →
      ∀ w u, Agree x true (shape L p x n).2.2 (procTime a) w u →
      directional Q L p x η Hh h a k n u = directional Q L p x η Hh h a k n w

variable (η : Ω L p x) (Hh : D11.Priorities x m) (h : Hd L p x)
    (s : Sample p x) (ht : 1 ≤ x.t) (a : Interval p x)

theorem sample_s (hS : SLocal Q L p x) (hc : a.cls = false) (hj : depart ht (procTime a) = s.j) :
    sInc Q L p x η Hh h a (s.view (procTime a)) =
      (M₀).base.zS p.ξ s.w (priorities x Hh s.w) η h (hits p x s.w s.D) a := by
  let g := s.view (procTime a)
  let b := a.len-1
  have he (hb : b = 0 ∨ hit p x g = b) :
      ((lookup x false b g).map (classSum Q L p x η Hh h a)).getD 0 =
        (M₀).base.Xa s.w (priorities x Hh s.w) η h a := by
    obtain ⟨u,hu,ha⟩ := s.completion ht hj false b hb
    change lookup x false b g = some u at hu
    rw [hu,Option.map_some,Option.getD_some,hS η Hh h a hc _ _ ha]
    rfl
  dsimp only [sInc,RDModel.zS]
  rw [s.hit_eq ht hj]
  by_cases hl : a.len = 1
  · rw [if_pos hl,if_pos hl,he (Or.inl (by simp [b,hl]))]
  · rw [if_neg hl,if_neg hl]
    by_cases hh : hit p x (s.view (procTime a)) = a.len-1
    · rw [if_pos hh,if_pos hh,he (Or.inr hh)]
    · rw [if_neg hh,if_neg hh]

theorem sample_term (hD : DLocal Q L p x) (hc : a.cls = true) (hj : depart ht (procTime a) = s.j)
    (k : Fin d) (n : Name L p x) (hn : iv L p x n = a) (hk : kind L p x n = .D k) :
    dTerm Q L p x η Hh h a (s.view (procTime a)) k n =
      MvPolynomial.C (bs L p x s.w η (procTime a) k) *
      ((if (shape L p x n).2.2 = 0 then 1
        else if (hits p x s.w s.D (procTime a)).val = (shape L p x n).2.2 then
          MvPolynomial.C (((qRev d p.κ p.c (shape L p x n).2.2 : ℝ) : ℂ))⁻¹ else 0) *
        (coef Q L p x s.w (priorities x Hh s.w) η n * phase L p x h n)) := by
  let g := s.view (procTime a)
  let b := (shape L p x n).2.2
  have he (hb : b = 0 ∨ hit p x g = b) :
      ((lookup x true b g).map (directional Q L p x η Hh h a k n)).getD 0 =
        directional Q L p x η Hh h a k n s.w := by
    obtain ⟨u,hu,ha⟩ := s.completion ht hj true b hb
    change lookup x true b g = some u at hu
    rw [hu,Option.map_some,Option.getD_some,hD η Hh h a hc k n hn hk _ _ ha]
  dsimp only [dTerm]
  rw [s.hit_eq ht hj]
  by_cases hl : (shape L p x n).2.2 = 0
  · rw [if_pos hl,if_pos hl,one_mul,he (Or.inl hl)]
    rfl
  · rw [if_neg hl,if_neg hl]
    by_cases hh : hit p x (s.view (procTime a)) = (shape L p x n).2.2
    · rw [if_pos hh,if_pos hh,he (Or.inr hh),directional,mul_left_comm]
    · rw [if_neg hh,if_neg hh,zero_mul,mul_zero]

private theorem weighted_sum {α : Type} (A : Finset α) (c B r : ℂ) (f g : α → RPol)
    (he : ∀ i ∈ A, f i = MvPolynomial.C B * g i) :
    MvPolynomial.C c * (MvPolynomial.C r * ∑ i ∈ A, f i) =
    MvPolynomial.C (c * B) * (MvPolynomial.C r * ∑ i ∈ A, g i) := by
  rw [map_mul,mul_assoc,mul_left_comm (MvPolynomial.C B),
    Finset.mul_sum A _ (MvPolynomial.C B),Finset.sum_congr rfl he]

theorem sample_d (hD : DLocal Q L p x) (hc : a.cls = true) (hj : depart ht (procTime a) = s.j) :
    dInc Q L p x η Hh h a (s.view (procTime a)) =
      (M₀).wD2 p.ξ s.w (priorities x Hh s.w) η h (hits p x s.w s.D) a := by
  dsimp only [dInc,RDModel2.wD2,RDModel.cHat]
  rw [s.slot_eq ht hj]
  refine sum_congr rfl fun k _ => ?_
  refine weighted_sum _ _ _ _ _ _ ?_
  intro n hn
  obtain ⟨hm,hk⟩ := mem_filter.mp hn
  exact sample_term Q L p x η Hh h s ht a hD hc hj k n
    (Option.some.inj (mem_filter.mp hm).2) hk

theorem path_product (y : Fin 6 → ℂ) (w : Word d x.t) (hw : x.P.live w)
    (D : Fin x.t → Fin (Table p x).k → List x.V) (ht : 1 ≤ x.t)
    (dir : Bool) (f : Interval p x → RPol)
    (hf : ∀ (j : Fin x.t) (v : WalkState x.V) (hr : x.P.run (stepHist x.t w j).2 = some v),
      ∀ a : Interval p x, a.cls = dir → depart ht (procTime a) = j →
        increment Q L p x η Hh h dir a
          ((⟨w,hw,D,j,v,hr⟩ : Sample p x).view (procTime a)) = f a) :
    pathScalar x.P (Table p x) (sd Q L p x dir η Hh h y) x.t w D =
      MvPolynomial.aeval y (∏ a ∈ (retained h.1).filter (fun a => a.cls = dir), (1 + f a)) := by
  rw [← Finset.prod_fiberwise _ (fun a => depart ht (procTime a)) _,map_prod]
  refine prod_congr rfl fun j _ => ?_
  obtain ⟨v,_,hr,_⟩ := AH.N.revLab_law_live_step x.P w hw j
  have hi : (stepHist x.t w j).1 < x.t := by rw [stepHist_fst]; omega
  have hj : Fin.rev (⟨(stepHist x.t w j).1,hi⟩ : Fin x.t) = j := by
    apply Fin.ext
    simp only [Fin.val_rev,stepHist_fst]
    omega
  rw [stepScalar,hr]
  dsimp only [sd]
  rw [dif_pos hi]
  rw [hj]
  apply congrArg (MvPolynomial.aeval y)
  refine prod_congr rfl fun a ha => ?_
  obtain ⟨ha,hj'⟩ := mem_filter.mp ha
  exact congrArg (1 + ·) (hf j v hr a (mem_filter.mp ha).2 hj')

theorem realSD_of_local (ht : 1 ≤ x.t) (hS : SLocal Q L p x) (hD : DLocal Q L p x) :
    FieldRealSD M₀ p.ξ L.K.ru L.K.rz L.K.rvv L.K.re := by
  intro η Hh h y _ w hw D _
  constructor
  · apply path_product Q L p x η Hh h y w hw D ht false
      ((M₀).base.zS p.ξ w (priorities x Hh w) η h (hits p x w D))
    intro j v hr a hc hj
    exact sample_s Q L p x η Hh h ⟨w,hw,D,j,v,hr⟩ ht a hS hc hj
  · apply path_product Q L p x η Hh h y w hw D ht true
      ((M₀).wD2 p.ξ w (priorities x Hh w) η h (hits p x w D))
    intro j v hr a hc hj
    exact sample_d Q L p x η Hh h ⟨w,hw,D,j,v,hr⟩ ht a hD hc hj

end CritFPTAS.CA1V2J.P23
end
