import CritFPTAS.citnDefsNodes

/-!
# citn node `gamT_target` (Node CN-F3: Proposition 11, core entries are Engine-A integrals)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:182`, theorem `CritFPTAS.CITN.gamT_target` (v1);
its type is `P_gamT_target` (`citnDefsNodes.lean:330`).  Proved here as `N.gamT_target`, assuming
the three frozen sub-nodes of `may_assume`: CN-F0 `cinst_target` (`P_cinst_target`), CN-F0b
`crun_live` (`P_crun_live`) and CN-F3a `stepK_eq` (`P_stepK_eq`), taken as explicit hypotheses.

Source (contact.md Proposition 11): "For `κ = (j−1, pred, cur, ℓ_κ, rep)`: `T_rep` is the list of
addresses in `rep`; it fixes `T`.  `Γ_{j,κ}[k,i] := ⟨y_{j,k}, L_{j,κ} y_{j−1,i}⟩_{μ_j}` equals
`|L|^{-1}·Π law(T_rep)·E_raw[F(p)]` … Counters … Arrival avoidance … Report tracker …
(deduplicate addresses, contact.check.md P5)"; at the last layer `y_{h,k}` is replaced by `1`
("integration against one").

## Proof

Write `κ = (t, pc, c, ℓ, rep)`.
1. **The right side keeps only the key's letter.** Split `w = ℓ' :: p` (`I14.sum_word_succ`); by
   `stepK_eq` (or by definition on a dead history) `stepK κ p ℓ' = 0` unless `ℓ' = ℓ`
   (`gamT_target_stepK_ne`), so the sum is `Σ_p lm(ℓ::p)·row(ℓ::p)·stepK κ p ℓ·yC cb p`.
2. **Dead key step** (slot `none`, or slot `y ∉ S`): a nonzero `stepK κ p ℓ` forces the end dart of
   `p` to be `(pc, c)` (`stepK_eq`), and then the step `ℓ` from that dart dies (`st.R ⊆ S`), so
   `lm(ℓ::p) = 0` (`gamT_target_term_zero`).
3. **Inconsistent report** (`mkReq = none`): two entries `x ≠ x'` of `rep.flatten` with the same
   address; the report condition of `stepK_eq` would give `x.2 = pastType p x.1 = x'.2`, so
   `stepK κ p ℓ = 0` for every `p` (`gamT_target_mkReq_none`).
4. **The main case** (`mkReq = some R`, `R = rep.flatten.dedup` with distinct addresses,
   `gamT_target_mkReq_some`): `cinst_target` turns the target into
   `Σ_p lm p · unary(p) · gamFin(state p)` along `cRun`; term by term (`gamT_target_term`), with
   `crun_live` at `⟨J, ca.D, cb.D, R, some y⟩`, cap `K = |R|` (premises: distinct addresses,
   `|R| ≤ |R|`, `y ∈ S`): the state is the end dart, the counters are `min(nCnt, J+1)`, and
   `unary = 1 ∧ tracker = nReq R` iff the report condition (`R` and `rep.flatten` have the same
   members) and `y ∈ st.R`, which is exactly `live(ℓ::p)` (`gamT_target_run_cons`).  The row factor
   is `B⁻¹·yC ca (ℓ::p)`: the end dart of `ℓ::p` is `(some c, y)` and
   `typeSet(ℓ::p) = insert (c,(pc,ℓ)) (typeSet p)` with the new type fresh
   (`gamT_target_typeSet_cons`: `cur` has not departed, `DirectedProblem.mem_R_iff`), so
   `nCnt(ℓ::p) = nCnt p + [type ∈ D]` (`gamT_target_nCnt_cons`); capping commutes with the
   increment (`gamT_target_colF_min`); at the last layer the row is `1/B`.  The column factor is
   `B⁻¹·yC cb p` (`gamT_target_yC_eq`).  `lm(ℓ::p) = lm p/(d!·d)`, `nL d = d!·d`
   (`KEnum.length_lettersQ`), and the `B²` cancels (`hB`).

## Reuse

Hypotheses `P_cinst_target`, `P_crun_live`, `P_stepK_eq` (frozen sub-nodes, `citnDefsNodes.lean`);
root: `I14.sum_word_succ`, `I14.endDart`, `I14.typeSet`, `DirectedProblem.mem_R_iff`,
`DirectedProblem.pastType_succ_of_run`, `DirectedProblem.run_inv` (`RunInv.cur_mem`, `.sub`),
`KEnum.length_lettersQ`; the term-by-term pattern of the sibling node files
`citnN_ghat_target.lean`, `citnN_gEnt_target.lean`; Mathlib `Finset.sum_eq_single`,
`Finset.insert_inter_of_mem`, `Finset.insert_inter_of_notMem`, `Finset.card_insert_of_notMem`,
`List.mem_dedup`, `List.nodup_dedup`, `List.Nodup.map_on`, `List.all_eq_true`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The run of a word with a most recent letter `ℓ`. -/
theorem gamT_target_run_cons (P : DirectedProblem V d) {t : ℕ} (ℓ : Letter d) (p : Word d t) :
    P.run (Fin.cons ℓ p : Word d (t + 1)) = (P.run p).bind fun st => P.step st ℓ := by
  show (P.run (Fin.tail (Fin.cons ℓ p : Word d (t + 1)))).bind
      (fun st => P.step st ((Fin.cons ℓ p : Word d (t + 1)) 0)) = _
  rw [Fin.tail_cons, Fin.cons_zero]

/-- The step from a live history whose slot is `y`: alive iff `y ∈ R`. -/
theorem gamT_target_run_cons_some (P : DirectedProblem V d) {t : ℕ} (ℓ : Letter d) (p : Word d t)
    {st : WalkState V} (hst : P.run p = some st) {y : V}
    (hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) = some y) :
    P.run (Fin.cons ℓ p : Word d (t + 1)) =
      if y ∈ st.R then some ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, y, some st.cur⟩
      else none := by
  rw [gamT_target_run_cons, hst, Option.bind_some]
  unfold DirectedProblem.step
  rw [hs]

/-- On a dead history the scalar step operator vanishes. -/
theorem gamT_target_stepK_dead (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d)
    {t : ℕ} (p : Word d t) (ℓ : Letter d) (h : P.run p = none) : stepK P 𝔗 κ p ℓ = 0 := by
  unfold stepK
  rw [h]

/-- A letter other than the key's letter gives a zero step. -/
theorem gamT_target_stepK_ne (H_stepK_eq : P_stepK_eq) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {t : ℕ} (pc : Option V) (c : V) (ℓ : Letter d)
    (rep : List (TrialReport V d)) (hlen : rep.length = 𝔗.k) (p : Word d t) (ℓ' : Letter d)
    (hne : ℓ' ≠ ℓ) : stepK P 𝔗 (t, pc, c, ℓ, rep) p ℓ' = 0 := by
  rcases hr : P.run p with _ | st
  · exact gamT_target_stepK_dead P 𝔗 _ p ℓ' hr
  · rw [H_stepK_eq P 𝔗 (t, pc, c, ℓ, rep) p ℓ' st hr rfl hlen]
    exact if_neg fun h => hne h.2.2.1.symm

/-- **Departure types of an extended live history**: `D(ℓ::p) = insert (cur, (pred, ℓ)) D(p)`,
the new type fresh (the current vertex has not departed: `mem_R_iff`, `RunInv.cur_mem`). -/
theorem gamT_target_typeSet_cons (P : DirectedProblem V d) {t : ℕ} (ℓ : Letter d) (p : Word d t)
    {st : WalkState V} (hst : P.run p = some st) :
    I14.typeSet P (Fin.cons ℓ p : Word d (t + 1)) =
        insert (st.cur, (st.pred, ℓ)) (I14.typeSet P p) ∧
      (st.cur, (st.pred, ℓ)) ∉ I14.typeSet P p := by
  have hnone : P.pastType p st.cur = none :=
    ((P.mem_R_iff p st hst st.cur).1 (P.run_inv p st hst).cur_mem).2.1
  have h0 : P.run (Fin.tail (Fin.cons ℓ p : Word d (t + 1))) = some st := by
    rw [Fin.tail_cons]; exact hst
  have hpt := P.pastType_succ_of_run (Fin.cons ℓ p : Word d (t + 1)) h0
  simp only [Fin.tail_cons, Fin.cons_zero] at hpt
  refine ⟨?_, ?_⟩
  · ext ⟨z, m⟩
    simp only [I14.typeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      hpt, Prod.mk.injEq]
    by_cases hz : st.cur = z
    · subst hz
      simp only [if_true, hnone, Option.some.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd h (by simp)
    · simp only [hz, if_false, false_and, false_or, Ne.symm hz]
  · simp [I14.typeSet, hnone]

/-- `nCnt` of an extended live history: one more if the new type is counted. -/
theorem gamT_target_nCnt_cons (P : DirectedProblem V d) {t : ℕ} (ℓ : Letter d) (p : Word d t)
    {st : WalkState V} (hst : P.run p = some st) (D : List (V × MoveType V d)) :
    nCnt P (Fin.cons ℓ p : Word d (t + 1)) D =
      nCnt P p D + if (st.cur, (st.pred, ℓ)) ∈ D then 1 else 0 := by
  obtain ⟨hT, hfresh⟩ := gamT_target_typeSet_cons P ℓ p hst
  unfold nCnt
  rw [hT]
  by_cases hD : (st.cur, (st.pred, ℓ)) ∈ D
  · rw [Finset.insert_inter_of_mem (List.mem_toFinset.2 hD),
      Finset.card_insert_of_notMem (fun h => hfresh (Finset.mem_inter.1 h).1), if_pos hD]
  · rw [Finset.insert_inter_of_notMem (fun h => hD (List.mem_toFinset.1 h)), if_neg hD]
    rfl

/-- Capping the counter at `J + 1` commutes with the clipped column factor. -/
theorem gamT_target_colF_min (θ B : ℚ) (J n e : ℕ) :
    colF θ B J (min n (J + 1) + e) = colF θ B J (n + e) := by
  unfold colF
  by_cases hn : n ≤ J
  · rw [min_eq_left (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- **The clipped column of a record as a column factor**: on a word with end dart `δ`,
`yC c q = B · [c.u = δ] · colF(nCnt q c.D)`. -/
theorem gamT_target_yC_eq (P : DirectedProblem V d) (θ B : ℚ) (hB : B ≠ 0) (J : ℕ)
    (c : HRec V d) {s : ℕ} (q : Word d s) (δ : Option V × V) (hq : I14.endDart P q = some δ) :
    yC P θ J c q =
      (B : ℝ) * ((if c.u.toDart = some δ then colF θ B J (nCnt P q c.D) else 0 : ℚ) : ℝ) := by
  have hBR : (B : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hB
  unfold yC
  rcases hcu : c.u with _ | ⟨p', v⟩
  · simp [WSt.toDart]
  · simp only [WSt.toDart, hq, Option.some.injEq]
    by_cases h1 : δ = (p', v)
    · subst h1
      simp only [true_and, if_true]
      unfold colF
      split_ifs
      · push_cast; field_simp
      · simp
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.symm)]
      simp

/-- **The report's required list** when `mkReq` succeeds: the deduplicated report, with distinct
addresses. -/
theorem gamT_target_mkReq_some {l R : List (V × Option (MoveType V d))} (h : mkReq l = some R) :
    R = l.dedup ∧ ∀ x ∈ R, ∀ x' ∈ R, x.1 = x'.1 → x = x' := by
  unfold mkReq at h
  simp only at h
  split_ifs at h with hall
  · cases h
    refine ⟨rfl, fun x hx x' hx' he => ?_⟩
    have h1 := (List.all_eq_true.1 hall) x hx
    have h2 := (List.all_eq_true.1 h1) x' hx'
    simpa [he] using h2

/-- **An inconsistent report** (`mkReq = none`): two different entries with one address. -/
theorem gamT_target_mkReq_none {l : List (V × Option (MoveType V d))} (h : mkReq l = none) :
    ∃ x ∈ l, ∃ x' ∈ l, x.1 = x'.1 ∧ x ≠ x' := by
  unfold mkReq at h
  simp only at h
  split_ifs at h with hall
  simp only [List.all_eq_true, not_forall] at hall
  obtain ⟨x, hx, x', hx', hne⟩ := hall
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_or, not_not] at hne
  exact ⟨x, List.mem_dedup.1 hx, x', List.mem_dedup.1 hx', hne.1, hne.2⟩

/-- **A zero term**: if, whenever the history has the key's end dart and report, the extended
history is dead, then the term of the right side vanishes. -/
theorem gamT_target_term_zero (H_stepK_eq : P_stepK_eq) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {t : ℕ} (pc : Option V) (c : V) (ℓ : Letter d)
    (rep : List (TrialReport V d)) (hlen : rep.length = 𝔗.k) (X Y : ℝ) (p : Word d t)
    (h : ∀ st : WalkState V, P.run p = some st → pc = st.pred → c = st.cur →
      (∀ x ∈ rep.flatten, P.pastType p x.1 = x.2) → lm P (Fin.cons ℓ p : Word d (t + 1)) = 0) :
    lm P (Fin.cons ℓ p : Word d (t + 1)) * X * stepK P 𝔗 (t, pc, c, ℓ, rep) p ℓ * Y = 0 := by
  rcases hr : P.run p with _ | st
  · rw [gamT_target_stepK_dead P 𝔗 _ p ℓ hr]; ring
  · rw [H_stepK_eq P 𝔗 (t, pc, c, ℓ, rep) p ℓ st hr rfl hlen]
    dsimp only
    split_ifs with hc
    · rw [h st hr hc.1 hc.2.1 hc.2.2.2]; ring
    · ring

/-- `lm` of a live history. -/
theorem gamT_target_lm_live (P : DirectedProblem V d) {t : ℕ} (p : Word d t)
    (hl : P.live p) : lm P p = mass d t := by
  simp [lm, hl]

/-- `lm` of a dead history. -/
theorem gamT_target_lm_dead (P : DirectedProblem V d) {t : ℕ} (p : Word d t)
    (hl : ¬ P.live p) : lm P p = 0 := by
  simp [lm, hl]

/-- The capped counter in the column factor (the case `e = 0` of `gamT_target_colF_min`). -/
theorem gamT_target_colF_min0 (θ B : ℚ) (J n : ℕ) :
    colF θ B J (min n (J + 1)) = colF θ B J n := by
  simpa using gamT_target_colF_min θ B J n 0

/-- **One history of the core target** (CN-F3, term by term, main case `mkReq = some R`): along the
run of the counter automaton of `⟨J, ca.D, cb.D, R, some y⟩` (tracker cap `|R|`), the scaled
integrand `|L|⁻¹ · Π law · B² · lm · unary · gamFin` is the term `lm(ℓ::p) · row(ℓ::p) · stepK κ p ℓ ·
yC cb p` of the exact core. -/
theorem gamT_target_term (H_crun_live : P_crun_live) (H_stepK_eq : P_stepK_eq)
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ) (hB : B ≠ 0) (J : ℕ) {t : ℕ}
    (last : Bool) (pc : Option V) (c : V) (ℓ : Letter d) (rep : List (TrialReport V d))
    (hlen : rep.length = 𝔗.k) (ca cb : HRec V d) {y : V} (hs : P.slots c pc (ℓ.1 ℓ.2) = some y)
    (hy : y ∈ P.S) {R : List (V × Option (MoveType V d))} (hR : mkReq rep.flatten = some R)
    (p : Word d t) :
    ((1 / (nL d : ℚ) : ℚ) : ℝ) *
        ((∏ i : Fin 𝔗.k, 𝔗.law i t pc c ℓ ((rep.getD i.val []).map Prod.fst) : ℚ) : ℝ) *
        ((B ^ 2 : ℚ) : ℝ) *
        (lm P p * ((cRun P ⟨J, ca.D, cb.D, R, some y⟩ R.length p).2.2 : ℝ) *
          (gamFin θ B J R.length pc c y ℓ last ca.u.toDart ca.D cb.u.toDart (nReq R)
            (cRun P ⟨J, ca.D, cb.D, R, some y⟩ R.length p).1 : ℝ)) =
      lm P (Fin.cons ℓ p : Word d (t + 1)) *
        (if last then 1 else yC P θ J ca (Fin.cons ℓ p : Word d (t + 1))) *
        stepK P 𝔗 (t, pc, c, ℓ, rep) p ℓ * yC P θ J cb p := by
  obtain ⟨hReq, hdist⟩ := gamT_target_mkReq_some hR
  have hRnd : R.Nodup := hReq ▸ List.nodup_dedup _
  have hnd : (R.map Prod.fst).Nodup :=
    List.Nodup.map_on (fun x hx x' hx' he => hdist x hx x' hx' he) hRnd
  have hmemR : ∀ x, x ∈ R ↔ x ∈ rep.flatten := fun x => by rw [hReq, List.mem_dedup]
  by_cases hl : P.live p
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := H_crun_live P ⟨J, ca.D, cb.D, R, some y⟩ R.length p st hst
    dsimp only at h1 h2 h3 h4 h5
    have hiff := h5 hnd le_rfl (fun y' hy' => by cases hy'; exact hy)
    rw [H_stepK_eq P 𝔗 (t, pc, c, ℓ, rep) p ℓ st hst rfl hlen, gamT_target_lm_live P p hl]
    dsimp only
    generalize (cRun P ⟨J, ca.D, cb.D, R, some y⟩ R.length p).2.2 = wt at h4 hiff ⊢
    generalize (cRun P ⟨J, ca.D, cb.D, R, some y⟩ R.length p).1 = u at h1 h2 h3 hiff ⊢
    rcases u with ⟨w, a, b, tr⟩
    dsimp only at h1 h2 h3 hiff
    subst h1
    by_cases hc : pc = st.pred ∧ c = st.cur ∧ ℓ = ℓ ∧ ∀ x ∈ rep.flatten, P.pastType p x.1 = x.2
    · obtain ⟨hpc, hcc, -, hrep⟩ := hc
      subst hpc hcc
      rw [if_pos (⟨rfl, rfl, rfl, hrep⟩ : st.pred = st.pred ∧ st.cur = st.cur ∧ ℓ = ℓ ∧
        ∀ x ∈ rep.flatten, P.pastType p x.1 = x.2)]
      have hrepR : ∀ x ∈ R, P.pastType p x.1 = x.2 := fun x hx => hrep x ((hmemR x).1 hx)
      have hrun := gamT_target_run_cons_some P ℓ p hst hs
      by_cases hyR : y ∈ st.R
      · obtain ⟨hw1, htr⟩ := hiff.2 ⟨hrepR, fun y' hy' => by cases hy'; exact hyR⟩
        subst hw1
        have hlc : P.live (Fin.cons ℓ p : Word d (t + 1)) := by
          unfold DirectedProblem.live; rw [hrun, if_pos hyR]; rfl
        have hedc : I14.endDart P (Fin.cons ℓ p : Word d (t + 1)) = some (some st.cur, y) := by
          unfold I14.endDart; rw [hrun, if_pos hyR]; rfl
        have hedp : I14.endDart P p = some (st.pred, st.cur) := by
          unfold I14.endDart; rw [hst]; rfl
        have hrow : (if last then (1 : ℝ) else yC P θ J ca (Fin.cons ℓ p : Word d (t + 1))) =
            (B : ℝ) * ((if last then 1 / B else
              if ca.u.toDart = some (some st.cur, y) then
                colF θ B J (a.val + if (st.cur, (st.pred, ℓ)) ∈ ca.D then 1 else 0) else 0 : ℚ) : ℝ) := by
          cases last
          · simp only [Bool.false_eq_true, if_false]
            rw [gamT_target_yC_eq P θ B hB J ca _ _ hedc, gamT_target_nCnt_cons P ℓ p hst,
              ← gamT_target_colF_min, ← h2]
          · simp only [if_true]
            push_cast
            field_simp
        have hcol : yC P θ J cb p = (B : ℝ) *
            ((if cb.u.toDart = some (st.pred, st.cur) then colF θ B J b.val else 0 : ℚ) : ℝ) := by
          rw [gamT_target_yC_eq P θ B hB J cb p _ hedp, ← gamT_target_colF_min0, ← h3]
        have hfin : (gamFin θ B J R.length st.pred st.cur y ℓ last ca.u.toDart ca.D cb.u.toDart
            (nReq R) (WSt.dart st.pred st.cur, a, b, tr) : ℝ) =
            ((if last then 1 / B else
              if ca.u.toDart = some (some st.cur, y) then
                colF θ B J (a.val + if (st.cur, (st.pred, ℓ)) ∈ ca.D then 1 else 0) else 0 : ℚ) : ℝ) *
            ((if cb.u.toDart = some (st.pred, st.cur) then colF θ B J b.val else 0 : ℚ) : ℝ) := by
          rw [← Rat.cast_mul]
          congr 1
          rw [gamFin, if_pos (⟨rfl, htr⟩ : WSt.dart st.pred st.cur = WSt.dart st.pred st.cur ∧
            tr.val = nReq R)]
        have hnL : ((1 / (nL d : ℚ) : ℚ) : ℝ) = ((d.factorial * d : ℕ) : ℝ)⁻¹ := by
          rw [show nL d = d.factorial * d from length_lettersQ d]
          push_cast
          ring
        rw [hrow, hcol, hfin, hnL, Rat.cast_prod, Rat.cast_pow, gamT_target_lm_live P _ hlc,
          show mass d (t + 1) = mass d t * ((d.factorial * d : ℕ) : ℝ)⁻¹ by
            simp [mass, pow_succ]]
        push_cast
        ring
      · have hlc : ¬ P.live (Fin.cons ℓ p : Word d (t + 1)) := by
          unfold DirectedProblem.live; rw [hrun, if_neg hyR]; simp
        have hz : (wt : ℝ) * (gamFin θ B J R.length st.pred st.cur y ℓ last ca.u.toDart ca.D
            cb.u.toDart (nReq R) (WSt.dart st.pred st.cur, a, b, tr) : ℝ) = 0 := by
          rcases h4 with rfl | rfl
          · simp
          · have htr : ¬ (tr.val = nReq R) := fun htr => hyR ((hiff.1 ⟨rfl, htr⟩).2 y rfl)
            rw [gamFin, if_neg (fun h => htr h.2)]
            simp
        rw [mul_assoc (mass d t), hz, gamT_target_lm_dead P _ hlc]
        ring
    · rw [if_neg hc]
      have hz : (wt : ℝ) * (gamFin θ B J R.length pc c y ℓ last ca.u.toDart ca.D
          cb.u.toDart (nReq R) (WSt.dart st.pred st.cur, a, b, tr) : ℝ) = 0 := by
        rcases h4 with rfl | rfl
        · simp
        · by_cases hg : WSt.dart st.pred st.cur = WSt.dart pc c ∧ tr.val = nReq R
          · exfalso
            obtain ⟨hd', htr⟩ := hg
            injection hd' with e1 e2
            exact hc ⟨e1.symm, e2.symm, rfl,
              fun x hx => (hiff.1 ⟨rfl, htr⟩).1 x ((hmemR x).2 hx)⟩
          · rw [gamFin, if_neg hg]
            simp
      rw [mul_assoc (mass d t), hz]
      ring
  · have hr : P.run p = none := by
      simpa [DirectedProblem.live] using hl
    rw [gamT_target_lm_dead P p hl, gamT_target_stepK_dead P 𝔗 _ p ℓ hr]
    ring

end Helpers

/-- **Node CN-F3 (contact.md Proposition 11: core entries are Engine-A integrals)**, from CN-F0
(`cinst_target`), CN-F0b (`crun_live`) and CN-F3a (`stepK_eq`).  Source: "For
`κ = (j−1, pred, cur, ℓ_κ, rep)`: `T_rep` is the list of addresses in `rep`; it fixes `T`.
`Γ_{j,κ}[k,i] := ⟨y_{j,k}, L_{j,κ} y_{j−1,i}⟩_{μ_j}` equals `|L|^{-1}·Π law(T_rep)·E_raw[F(p)]` …
Counters … Arrival avoidance … Report tracker … (deduplicate addresses, contact.check.md P5)"; at
the last layer `y_{h,k}` is replaced by `1` ("integration against one"). -/
theorem gamT_target (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live)
    (H_stepK_eq : P_stepK_eq) : P_gamT_target := by
  intro V _ _ d hd P 𝔗 θ B hB J t last κ hκ hlen ca cb
  obtain ⟨t', pc, c, ℓ, rep⟩ := κ
  have ht : t = t' := hκ.symm
  subst ht
  have hlen' : rep.length = 𝔗.k := hlen
  -- the right side keeps only the key's letter
  rw [I14.sum_word_succ]
  simp only [Fin.tail_cons, Fin.cons_zero]
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne => Finset.sum_eq_zero fun p _ => by
      rw [gamT_target_stepK_ne H_stepK_eq P 𝔗 pc c ℓ rep hlen' p ℓ' hne]; ring)
    (fun h => absurd (Finset.mem_univ ℓ) h)]
  unfold gamTgt
  dsimp only
  rcases hs : P.slots c pc (ℓ.1 ℓ.2) with _ | y
  · -- the key's step is dead: the slot is missing
    dsimp only
    rw [Rat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun p _ =>
      gamT_target_term_zero H_stepK_eq P 𝔗 pc c ℓ rep hlen' _ _ p ?_
    intro st hst hpc hcc _
    apply gamT_target_lm_dead
    unfold DirectedProblem.live
    rw [gamT_target_run_cons, hst, Option.bind_some]
    unfold DirectedProblem.step
    rw [← hpc, ← hcc, hs]
    simp
  · dsimp only
    by_cases hy : y ∈ P.S
    · rw [if_pos hy]
      rcases hR : mkReq rep.flatten with _ | R
      · -- the report is inconsistent: two different types for one address
        dsimp only
        rw [Rat.cast_zero]
        symm
        obtain ⟨x, hx, x', hx', he, hne⟩ := gamT_target_mkReq_none hR
        refine Finset.sum_eq_zero fun p _ => ?_
        rcases hr : P.run p with _ | st
        · rw [gamT_target_stepK_dead P 𝔗 _ p ℓ hr]; ring
        · have hc : ¬ (pc = st.pred ∧ c = st.cur ∧ ℓ = ℓ ∧
              ∀ x ∈ rep.flatten, P.pastType p x.1 = x.2) := by
            rintro ⟨-, -, -, hrep⟩
            have hx2 : P.pastType p x.1 = x'.2 := by rw [he]; exact hrep x' hx'
            exact hne (Prod.ext he ((hrep x hx).symm.trans hx2))
          rw [H_stepK_eq P 𝔗 (t, pc, c, ℓ, rep) p ℓ st hr rfl hlen', if_neg hc]
          ring
      · -- the main case
        dsimp only
        have hT := H_cinst_target hd P ⟨J, ca.D, cb.D, R, some y⟩ R.length t
          (gamFin θ B J R.length pc c y ℓ last ca.u.toDart ca.D cb.u.toDart (nReq R))
        simp only [Rat.cast_mul]
        rw [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ =>
          gamT_target_term H_crun_live H_stepK_eq P 𝔗 θ B hB J last pc c ℓ rep hlen' ca cb hs hy
            hR p
    · -- the key's step is dead: the slot vertex is outside `S`
      rw [if_neg hy, Rat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun p _ =>
        gamT_target_term_zero H_stepK_eq P 𝔗 pc c ℓ rep hlen' _ _ p ?_
      intro st hst hpc hcc _
      apply gamT_target_lm_dead
      unfold DirectedProblem.live
      rw [gamT_target_run_cons_some P ℓ p hst (by rw [← hpc, ← hcc]; exact hs),
        if_neg (fun h => hy ((P.run_inv p st hst).sub h))]
      simp

section Verbatim

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The frozen statement `CritFPTAS.CITN.gamT_target` (`CITNNodes.lean:182`, v1), restated
verbatim with the assumed frozen sub-nodes `cinst_target` (`P_cinst_target`), `crun_live`
(`P_crun_live`) and `stepK_eq` (`P_stepK_eq`) as explicit hypotheses. -/
theorem gamT_target_proof (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live)
    (H_stepK_eq : P_stepK_eq)
    (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ)
    (hB : B ≠ 0) (J t : ℕ) (last : Bool) (κ : TKey V d) (hκ : κ.1 = t)
    (hlen : κ.2.2.2.2.length = 𝔗.k) (ca cb : HRec V d) :
    (gamTgt P 𝔗 θ B J t last κ ca cb : ℝ) =
      ∑ w : Word d (t + 1), lm P w * (if last then 1 else yC P θ J ca w) *
        stepK P 𝔗 κ (Fin.tail w) (w 0) * yC P θ J cb (Fin.tail w) :=
  gamT_target H_cinst_target H_crun_live H_stepK_eq hd P 𝔗 θ B hB J t last κ hκ hlen ca cb

end Verbatim

end CritFPTAS.CITN.N
