import CritFPTAS.citnDefsNodes

/-!
# citn node `crun_live` (Node CN-F0b: counters, tracker and avoidance of the counter automaton on
# live words)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:360`, theorem `CritFPTAS.CITN.crun_live` (v1); its
type is `P_crun_live` (`citnDefsNodes.lean:491`).  Proved here as `N.crun_live_proof` (the frozen
binder list verbatim) and as `N.crun_live : P_crun_live`.  No other node is assumed (`may_assume`
empty).

Source (Proposition 11): "**Counters.** Two capped counters, against `D(W_{j,k})` and
`D(W_{j−1,i})`. … **Arrival avoidance.** `1{x ∉ E(p)}` for the fixed vertex `x` … is a product of
unary factors `1{x ∉ ε_i}`. **Report tracker.** For each address `a ∈ T_rep`, `pastType p a` must
equal `rep(a)`. On live words each site departs at most once, so a counter of matched non-empty
addresses (at most `|T_rep| + 1` states) suffices, with a unary kill on a departure from an address
whose prescribed type differs or is `none`."

## Proof

Induction on the word with a run invariant (`crun_live_inv`) on live `q` (`P.run q = some st`):

1. **walk** — the automaton's walk component is the dart `(st.pred, st.cur)`; on a live move the
   slot exists and lies in `st₀.R ⊆ S` (`run_inv`), so `cStep` follows `Process.step`;
2. **types** — the departing site `c = st₀.cur` has no past type (`mem_R_iff`), so
   `D(ℓ :: p) = insert (c, (pred, ℓ)) D(p)` disjointly (`pastType_succ_of_run`) and each counter
   grows by `1{(c,(pred,ℓ)) ∈ D}`; `capInc` iterates `min · (J+1)`;
3. **erased list** — `v ∈ st.R ↔ v ∈ S ∧ v ∉ (cRun q).2.1` (every move erases `cur` and the earlier
   slots, `earlierL`);
4. **tracker** (`crun_live_trk`, abstract in the old/new past-type functions) — with distinct
   addresses `find?` returns the unique entry at `c`; "every listed address has past type `none` or
   its prescribed type" is preserved iff the tracker step is ok, and then the count is the number
   of listed addresses that departed (never capped, as it is `≤ |req| ≤ K`);
5. **avoidance** — the unary product is `1` iff the tracker never killed and the avoided vertex is
   in no erased set.

The final iff (`crun_live_proof`) compares filter lengths (`crun_live_filter_eq`: if `p → r` on a
list and `|filter p| = |filter r|`, then `r → p` on it): count `= nReq` and tracker consistency give
"every listed address has its prescribed past type"; avoidance in `S` is membership in `st.R`.

## Reuse

`DirectedProblem.run_inv`, `step_eq_some`, `mem_earlier` (Process); `DirectedProblem.mem_R_iff`,
`pastType_succ_of_run` (PublicTableBall); the `earlierL` membership pattern of
`citnN_kcol_split.lean` (`kcol_split_mem_earlierL`, re-proved here, two lines, since node files may
not import each other); Mathlib `Finset.insert_inter_of_mem`, `Finset.insert_inter_of_notMem`,
`Finset.card_insert_of_notMem`, `List.find?_eq_none`, `List.find?_eq_some_iff_append`,
`List.nodup_cons`, `List.Nodup.of_append_right`, `List.filter_congr`, `List.filter_append`,
`List.length_filter_le`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA

section CrunLive

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `earlierL` lists the vertices of `earlier` (as `kcol_split_mem_earlierL`). -/
theorem crun_live_mem_earlierL (P : DirectedProblem V d) (st : WalkState V) (ℓ : Letter d)
    (v : V) : v ∈ earlierL P st.pred st.cur ℓ ↔ v ∈ P.earlier st ℓ.1 ℓ.2 := by
  rw [P.mem_earlier]
  simp [earlierL, List.mem_filterMap]

/-- The value of a capped increment. -/
theorem crun_live_capInc_val {J : ℕ} (a : Fin (J + 2)) (b : Bool) :
    ((capInc a b : Fin (J + 2)) : ℕ) = if b = true then min (a.val + 1) (J + 1) else a.val := by
  cases b <;> rfl

/-- The run at the empty word. -/
theorem crun_live_cRun_zero (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (q : Word d 0) :
    cRun P cs K q = ((.dart none P.root, 0, 0, 0), [], 1) := rfl

/-- The equation of `cRun` at a nonempty word. -/
theorem crun_live_cRun_succ (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) {m : ℕ}
    (q : Word d (m + 1)) :
    cRun P cs K q =
      ((cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).1,
        (cRun P cs K (Fin.tail q)).2.1 ++ (cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).2.2.1,
        (cRun P cs K (Fin.tail q)).2.2 * (cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).2.2.2) :=
  rfl

/-- One move of the counter automaton at a dart whose slot is `x ∈ S`. -/
theorem crun_live_cStep (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (p : Option V) (c x : V)
    (a b : Fin (cs.J + 2)) (t : Fin (K + 2)) (ℓ : Letter d)
    (h : P.slots c p (ℓ.1 ℓ.2) = some x) (hx : x ∈ P.S) :
    cStep P cs K (.dart p c, a, b, t) ℓ =
      ((.dart (some c) x, capInc a (decide ((c, (p, ℓ)) ∈ cs.Da)),
          capInc b (decide ((c, (p, ℓ)) ∈ cs.Db)), (trkStep (K := K) cs.req c (p, ℓ) t).2),
        some x, c :: earlierL P p c ℓ,
        if (trkStep (K := K) cs.req c (p, ℓ) t).1 = true ∧
            ∀ y, cs.xa = some y → y ∉ c :: earlierL P p c ℓ then 1 else 0) := by
  rcases hxa : cs.xa with _ | y
  · simp [cStep, h, hx, hxa]
  · simp [cStep, h, hx, hxa]

/-- The tracker step when no listed address is at `c`. -/
theorem crun_live_trk_none {req : List (V × Option (MoveType V d))} {c : V} {mt : MoveType V d}
    {K : ℕ} (t : Fin (K + 2)) (h : req.find? (fun x => decide (x.1 = c)) = none) :
    trkStep (K := K) req c mt t = (true, t) := by
  simp [trkStep, h]

/-- The tracker step at an address with prescribed type `none`. -/
theorem crun_live_trk_some_none {req : List (V × Option (MoveType V d))} {c a : V}
    {mt : MoveType V d} {K : ℕ} (t : Fin (K + 2))
    (h : req.find? (fun x => decide (x.1 = c)) = some (a, none)) :
    trkStep (K := K) req c mt t = (false, t) := by
  simp [trkStep, h]

/-- The tracker step at an address with prescribed type `some τ`. -/
theorem crun_live_trk_some_some {req : List (V × Option (MoveType V d))} {c a : V}
    {mt τ : MoveType V d} {K : ℕ} (t : Fin (K + 2))
    (h : req.find? (fun x => decide (x.1 = c)) = some (a, some τ)) :
    trkStep (K := K) req c mt t = if τ = mt then (true, capInc t true) else (false, t) := by
  simp [trkStep, h]

/-- **The report tracker, abstractly.**  Old and new past-type functions `H`, `H'` differing only
at the departing site `c` (no past type before, `mt` after); distinct addresses.  (1) "every listed
address has past type `none` or its prescribed type" holds after the move iff it held before and
the tracker step is ok; (2) on an ok step, a count equal to the number of departed listed addresses
stays equal to it (the cap `K + 1` is never reached when that number is `≤ K`). -/
theorem crun_live_trk (req : List (V × Option (MoveType V d))) (hnd : (req.map Prod.fst).Nodup)
    (H H' : V → Option (MoveType V d)) (c : V) (mt : MoveType V d)
    (hc : H c = none) (hc' : H' c = some mt) (hne : ∀ z, z ≠ c → H' z = H z) {K : ℕ}
    (t : Fin (K + 2)) :
    ((∀ x ∈ req, H' x.1 = none ∨ H' x.1 = x.2) ↔
      (∀ x ∈ req, H x.1 = none ∨ H x.1 = x.2) ∧ (trkStep (K := K) req c mt t).1 = true) ∧
    ((trkStep (K := K) req c mt t).1 = true →
      (t : ℕ) = (req.filter fun x => (H x.1).isSome).length →
      (req.filter fun x => (H' x.1).isSome).length ≤ K →
      ((trkStep (K := K) req c mt t).2 : ℕ) = (req.filter fun x => (H' x.1).isSome).length) := by
  rcases hf : req.find? (fun x => decide (x.1 = c)) with _ | ⟨a, o⟩
  · -- no listed address departs
    rw [crun_live_trk_none t hf]
    rw [List.find?_eq_none] at hf
    have hx : ∀ x ∈ req, x.1 ≠ c := fun x hx h => hf x hx (by simpa using h)
    have hfl : (req.filter fun x => (H' x.1).isSome) = (req.filter fun x => (H x.1).isSome) :=
      List.filter_congr (fun x hxm => by rw [hne _ (hx x hxm)])
    refine ⟨?_, ?_⟩
    · simp only [and_true]
      constructor
      · intro h x hxm
        rw [← hne _ (hx x hxm)]
        exact h x hxm
      · intro h x hxm
        rw [hne _ (hx x hxm)]
        exact h x hxm
    · intro _ ht _
      rw [hfl]
      exact ht
  · -- the unique listed address at `c`
    obtain ⟨hp, as, bs, hreq, has⟩ := List.find?_eq_some_iff_append.1 hf
    have hac : a = c := by simpa using hp
    subst hac
    have has' : ∀ x ∈ as, x.1 ≠ a := fun x hx h => by simpa [h] using has x hx
    have hbs' : ∀ x ∈ bs, x.1 ≠ a := by
      intro x hx h
      rw [hreq, List.map_append, List.map_cons] at hnd
      have h2 := (List.nodup_cons.1 hnd.of_append_right).1
      exact h2 (List.mem_map.2 ⟨x, hx, h⟩)
    have hoth : ∀ x ∈ req, x ≠ (a, o) → x.1 ≠ a := by
      intro x hx hxo
      rw [hreq] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact has' x hx
      · exact absurd hx hxo
      · exact hbs' x hx
    have hmem : (a, o) ∈ req := by rw [hreq]; simp
    -- the tracker is ok iff the prescribed type is `some mt`
    have hok : ∀ x ∈ req, x ≠ (a, o) → ((H' x.1 = none ∨ H' x.1 = x.2) ↔
        (H x.1 = none ∨ H x.1 = x.2)) := by
      intro x hx hxo
      rw [hne _ (hoth x hx hxo)]
    have key : (∀ x ∈ req, H' x.1 = none ∨ H' x.1 = x.2) ↔
        (∀ x ∈ req, H x.1 = none ∨ H x.1 = x.2) ∧ o = some mt := by
      constructor
      · intro h
        refine ⟨fun x hx => ?_, ?_⟩
        · by_cases hxo : x = (a, o)
          · subst hxo; exact Or.inl hc
          · exact (hok x hx hxo).1 (h x hx)
        · rcases h _ hmem with h1 | h1
          · simp [hc'] at h1
          · simp only [hc'] at h1
            exact h1.symm
      · rintro ⟨h, ho⟩ x hx
        by_cases hxo : x = (a, o)
        · subst hxo; exact Or.inr (by simp [hc', ho])
        · exact (hok x hx hxo).2 (h x hx)
    rw [key]
    rcases o with _ | τ
    · rw [crun_live_trk_some_none t hf]
      simp
    · rw [crun_live_trk_some_some t hf]
      by_cases hτ : τ = mt
      · subst hτ
        rw [if_pos rfl]
        refine ⟨by simp, fun _ ht hle => ?_⟩
        have hcnt : (req.filter fun x => (H' x.1).isSome).length =
            (req.filter fun x => (H x.1).isSome).length + 1 := by
          have e1 : (as.filter fun x => (H' x.1).isSome) = (as.filter fun x => (H x.1).isSome) :=
            List.filter_congr (fun x hxm => by rw [hne _ (has' x hxm)])
          have e2 : (bs.filter fun x => (H' x.1).isSome) = (bs.filter fun x => (H x.1).isSome) :=
            List.filter_congr (fun x hxm => by rw [hne _ (hbs' x hxm)])
          rw [hreq, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons, e1,
            e2]
          simp [hc, hc']
          omega
        show ((capInc t true : Fin (K + 2)) : ℕ) = _
        rw [crun_live_capInc_val]
        simp only [if_true]
        omega
      · simp [hτ]

/-- **Filter lengths.**  If `p → r` on a list and the two filters have the same length, then
`r → p` on it. -/
theorem crun_live_filter_eq {α : Type} (p r : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → r x = true) →
      (l.filter p).length ≤ (l.filter r).length ∧
      ((l.filter p).length = (l.filter r).length → ∀ x ∈ l, r x = true → p x = true)
  | [] => by simp
  | a :: l => by
    intro h
    obtain ⟨ih1, ih2⟩ := crun_live_filter_eq p r l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    rw [List.filter_cons, List.filter_cons]
    cases hpa : p a <;> cases hra : r a
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨ih1, fun he x hx hrx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hra] at hrx
      · exact ih2 he x hx hrx
    · simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
      refine ⟨by omega, fun he => by omega⟩
    · simp [hpa, hra] at ha
    · simp only [if_true, List.length_cons]
      refine ⟨by omega, fun he x hx hrx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hpa
      · exact ih2 (by omega) x hx hrx

/-- **The run invariant** of the counter automaton on a live word `q` (end state `st`): the walk
component is the end dart; the counters are `min(|D(q) ∩ D|, J+1)`; the unary product is `0` or
`1`; the remaining set is `S` minus the erased list; and (distinct addresses, at most `K`) the
unary product is `1` iff the tracker is consistent (every listed address has past type `none` or
its prescribed type) and the avoided vertex is in no erased set, in which case the tracker count is
the number of listed addresses that departed. -/
theorem crun_live_inv (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) :
    ∀ {s : ℕ} (q : Word d s) (st : WalkState V), P.run q = some st →
      (cRun P cs K q).1.1 = .dart st.pred st.cur ∧
      ((cRun P cs K q).1.2.1 : ℕ) = min (nCnt P q cs.Da) (cs.J + 1) ∧
      ((cRun P cs K q).1.2.2.1 : ℕ) = min (nCnt P q cs.Db) (cs.J + 1) ∧
      ((cRun P cs K q).2.2 = 0 ∨ (cRun P cs K q).2.2 = 1) ∧
      (∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ (cRun P cs K q).2.1) ∧
      ((cs.req.map Prod.fst).Nodup → cs.req.length ≤ K →
        ((cRun P cs K q).2.2 = 1 ↔
          (∀ x ∈ cs.req, P.pastType q x.1 = none ∨ P.pastType q x.1 = x.2) ∧
            ∀ y, cs.xa = some y → y ∉ (cRun P cs K q).2.1) ∧
        ((cRun P cs K q).2.2 = 1 →
          ((cRun P cs K q).1.2.2.2 : ℕ) =
            (cs.req.filter fun x => (P.pastType q x.1).isSome).length))
  | 0, q, st, h => by
    have h' : st = ⟨P.S, P.root, none⟩ := (Option.some.inj h).symm
    subst h'
    have hpt : ∀ v, P.pastType q v = none := fun v => rfl
    have hts : ∀ D : List (V × MoveType V d), nCnt P q D = 0 := by
      intro D
      simp [nCnt, I14.typeSet, hpt]
    rw [crun_live_cRun_zero]
    refine ⟨rfl, by simp [hts], by simp [hts], Or.inr rfl, fun v => by simp, fun _ _ => ?_⟩
    simp [hpt]
  | s + 1, q, st, h => by
    have hq : P.run q = (P.run (Fin.tail q)).bind (fun st => P.step st (q 0)) := rfl
    rw [hq] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have I0 := P.run_inv (Fin.tail q) st0 h0
    have huS : u ∈ P.S := I0.sub huR
    have hcur : P.pastType (Fin.tail q) st0.cur = none :=
      ((P.mem_R_iff _ st0 h0 st0.cur).1 I0.cur_mem).2.1
    have hpt : ∀ z, P.pastType q z =
        if st0.cur = z then some (st0.pred, q 0) else P.pastType (Fin.tail q) z :=
      P.pastType_succ_of_run q h0
    -- the type set grows by the departure type of `st0.cur`
    have hnts : (st0.cur, (st0.pred, q 0)) ∉ I14.typeSet P (Fin.tail q) := by
      simp [I14.typeSet, hcur]
    have hts : I14.typeSet P q = insert (st0.cur, (st0.pred, q 0)) (I14.typeSet P (Fin.tail q)) := by
      ext ⟨v, τ⟩
      simp only [I14.typeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq, hpt]
      by_cases hv : st0.cur = v
      · subst hv
        simp [hcur, eq_comm]
      · simp [hv, Ne.symm hv]
    have hn : ∀ D : List (V × MoveType V d), nCnt P q D =
        nCnt P (Fin.tail q) D + if (st0.cur, (st0.pred, q 0)) ∈ D then 1 else 0 := by
      intro D
      unfold nCnt
      rw [hts]
      by_cases hm : (st0.cur, (st0.pred, q 0)) ∈ D
      · rw [Finset.insert_inter_of_mem (List.mem_toFinset.2 hm),
          Finset.card_insert_of_notMem (fun h => hnts (Finset.mem_inter.1 h).1), if_pos hm]
      · rw [Finset.insert_inter_of_notMem (fun h => hm (List.mem_toFinset.1 h)), if_neg hm]
        rfl
    -- the run on the tail
    have IH := crun_live_inv P cs K (Fin.tail q) st0 h0
    rw [crun_live_cRun_succ]
    rcases hR : cRun P cs K (Fin.tail q) with ⟨⟨w0, a, b, t⟩, E0, u0⟩
    rw [hR] at IH
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := IH
    simp only at ih1 ih2 ih3 ih4 ih5 ih6
    subst ih1
    simp only
    rw [crun_live_cStep P cs K st0.pred st0.cur u a b t (q 0) hu huS]
    simp only
    have hcap : ∀ (D : List (V × MoveType V d)) (a' : Fin (cs.J + 2)),
        (a' : ℕ) = min (nCnt P (Fin.tail q) D) (cs.J + 1) →
        ((capInc a' (decide ((st0.cur, (st0.pred, q 0)) ∈ D)) : Fin (cs.J + 2)) : ℕ) =
          min (nCnt P q D) (cs.J + 1) := by
      intro D a' ha'
      rw [crun_live_capInc_val, hn D]
      by_cases hm : (st0.cur, (st0.pred, q 0)) ∈ D
      · simp only [hm, decide_true, if_true]
        omega
      · simp only [hm, decide_false, Bool.false_eq_true, if_false]
        omega
    refine ⟨trivial, hcap cs.Da a ih2, hcap cs.Db b ih3, ?_, ?_, ?_⟩
    · rcases ih4 with h4 | h4 <;> rw [h4] <;> split_ifs <;> simp
    · intro v
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_append, List.mem_cons,
        ← crun_live_mem_earlierL, ih5 v]
      tauto
    · intro hnd hlen
      obtain ⟨T1, T2⟩ := crun_live_trk cs.req hnd (P.pastType (Fin.tail q)) (P.pastType q)
        st0.cur (st0.pred, q 0) hcur (by rw [hpt]; simp)
        (fun z hz => by rw [hpt, if_neg (Ne.symm hz)]) t
      obtain ⟨ih61, ih62⟩ := ih6 hnd hlen
      have hle : (cs.req.filter fun x => (P.pastType q x.1).isSome).length ≤ K :=
        (List.length_filter_le _ _).trans hlen
      have hu1 : ∀ w : ℚ, (w = 0 ∨ w = 1) → (u0 * w = 1 ↔ u0 = 1 ∧ w = 1) := by
        intro w hw
        rcases ih4 with h4 | h4 <;> rcases hw with hw | hw <;> simp [h4, hw]
      have hw1 : ((if (trkStep (K := K) cs.req st0.cur (st0.pred, q 0) t).1 = true ∧
            ∀ y, cs.xa = some y → y ∉ st0.cur :: earlierL P st0.pred st0.cur (q 0)
            then (1 : ℚ) else 0) = 1) ↔
          ((trkStep (K := K) cs.req st0.cur (st0.pred, q 0) t).1 = true ∧
            ∀ y, cs.xa = some y → y ∉ st0.cur :: earlierL P st0.pred st0.cur (q 0)) := by
        split_ifs with hh
        · exact ⟨fun _ => hh, fun _ => rfl⟩
        · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hh⟩
      have hav : (∀ y, cs.xa = some y → y ∉ E0 ++ st0.cur :: earlierL P st0.pred st0.cur (q 0)) ↔
          (∀ y, cs.xa = some y → y ∉ E0) ∧
            ∀ y, cs.xa = some y → y ∉ st0.cur :: earlierL P st0.pred st0.cur (q 0) := by
        constructor
        · intro h
          exact ⟨fun y hy hm => h y hy (List.mem_append_left _ hm),
            fun y hy hm => h y hy (List.mem_append_right _ hm)⟩
        · rintro ⟨h0, h1⟩ y hy hm
          rcases List.mem_append.1 hm with hm | hm
          · exact h0 y hy hm
          · exact h1 y hy hm
      rw [hu1 _ (by split_ifs <;> simp), T1]
      refine ⟨?_, fun h1 => ?_⟩
      · rw [ih61, hw1, hav]
        constructor
        · rintro ⟨⟨hT, hA0⟩, htr, hA1⟩
          exact ⟨⟨hT, htr⟩, hA0, hA1⟩
        · rintro ⟨⟨hT, htr⟩, hA0, hA1⟩
          exact ⟨⟨hT, hA0⟩, htr, hA1⟩
      · exact T2 (hw1.1 h1.2).1 (ih62 h1.1) hle

/-- **Node CN-F0b with the frozen binder list.** -/
theorem crun_live_proof (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) {s : ℕ} (q : Word d s)
    (st : WalkState V) (hst : P.run q = some st) :
    (cRun P cs K q).1.1 = .dart st.pred st.cur ∧
    ((cRun P cs K q).1.2.1 : ℕ) = min (nCnt P q cs.Da) (cs.J + 1) ∧
    ((cRun P cs K q).1.2.2.1 : ℕ) = min (nCnt P q cs.Db) (cs.J + 1) ∧
    ((cRun P cs K q).2.2 = 0 ∨ (cRun P cs K q).2.2 = 1) ∧
    ((cs.req.map Prod.fst).Nodup → cs.req.length ≤ K → (∀ y, cs.xa = some y → y ∈ P.S) →
      ((cRun P cs K q).2.2 = 1 ∧ ((cRun P cs K q).1.2.2.2 : ℕ) = nReq cs.req ↔
        (∀ x ∈ cs.req, P.pastType q x.1 = x.2) ∧ ∀ y, cs.xa = some y → y ∈ st.R)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := crun_live_inv P cs K q st hst
  refine ⟨i1, i2, i3, i4, fun hnd hlen hS => ?_⟩
  obtain ⟨j1, j2⟩ := i6 hnd hlen
  have hav : (∀ y, cs.xa = some y → y ∉ (cRun P cs K q).2.1) ↔
      ∀ y, cs.xa = some y → y ∈ st.R := by
    constructor
    · intro h y hy
      exact (i5 y).2 ⟨hS y hy, h y hy⟩
    · intro h y hy
      exact ((i5 y).1 (h y hy)).2
  have hnR : nReq cs.req = (cs.req.filter fun x => x.2.isSome).length := rfl
  constructor
  · rintro ⟨h1, hc⟩
    obtain ⟨htr, hy⟩ := j1.1 h1
    refine ⟨fun x hx => ?_, hav.1 hy⟩
    have hpr : ∀ x ∈ cs.req, (P.pastType q x.1).isSome = true → x.2.isSome = true := by
      intro x hx hpx
      rcases htr x hx with h | h
      · simp [h] at hpx
      · rw [← h]; exact hpx
    have hlen' : (cs.req.filter fun x => (P.pastType q x.1).isSome).length =
        (cs.req.filter fun x => x.2.isSome).length := by
      rw [← hnR, ← hc, j2 h1]
    have hrp := (crun_live_filter_eq (fun x : V × Option (MoveType V d) => (P.pastType q x.1).isSome)
      (fun x => x.2.isSome) cs.req hpr).2 hlen' x hx
    rcases htr x hx with h | h
    · rcases hx2 : x.2 with _ | τ
      · rw [h]
      · have := hrp (by simp [hx2])
        simp [h] at this
    · exact h
  · rintro ⟨hall, hy⟩
    have h1 : (cRun P cs K q).2.2 = 1 := j1.2 ⟨fun x hx => Or.inr (hall x hx), hav.2 hy⟩
    refine ⟨h1, ?_⟩
    rw [j2 h1, hnR]
    congr 1
    exact List.filter_congr (fun x hx => by rw [hall x hx])

end CrunLive

/-- **Node CN-F0b `crun_live`**, as the frozen proposition. -/
theorem crun_live : P_crun_live := by
  intro V _ _ d P cs K s q st hst
  exact crun_live_proof P cs K q st hst

end CritFPTAS.CITN.N
