import CritFPTAS.citnDefsNodes

/-!
# citn node `cinst_target` (Node CN-F0: the Engine-A target of a counter instance)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:342`, theorem `CritFPTAS.CITN.cinst_target`
(v1); its type is `P_cinst_target` (`citnDefsNodes.lean:484`).  Proved here as
`N.cinst_target : P_cinst_target` and, with the frozen statement written out verbatim, as
`N.cinst_target_proof`; no assumed node (`may_assume` empty).

Source (§5.3, Setting): "`live(w) = Π_j c_j(u_j,ℓ_j) · Π_{i<j} 1{y_j ∉ ε_i}` … Weights: unary
`a_j(u,ℓ) ∈ [−1,1]` and a final weight `f(u_s) ∈ [−1,1]`. Target:
`T = Σ_w mass_s live(w) Π_j a_j f(u_s)`."

## Proof

1. **The run with Engine A's pair factor** `cinst_target_hRun u E w q`: like `cRun`, but from an
   arbitrary automaton state `u`, erased list `E` and weight `w`, and every move's unary weight is
   replaced by `0` when its arrival lies in the accumulated erased list (`hit`).  Its state and
   erased list from `cStart` are those of `cRun` (`cinst_target_hRun_fst`).
2. **Snoc** (`cinst_target_hRun_snoc`): the *first* move of a word (`Fin.snoc q ℓ`, the oldest
   letter is the last index) can be peeled off into the start data:
   `hRun u E w (snoc q ℓ) = hRun (next u ℓ) (E ++ ers u ℓ) (w · a(u,ℓ,E)) q`.  This matches
   `exInt`'s recursion, which splits the first move.
3. **Unrolling** (`cinst_target_sum`, the pattern of ENGINE-A's `exInt_eq_wsum`, over `Fin.snoc`
   instead of `Fin.cons`, and over `Letter d` instead of `Fin (nL d)`):
   `Σ_q hRun-weight · fin(hRun-state) = w · L^r · exInt I j r u E`, by induction on `r`; the
   letters `Fin (nL d)` of `cInst` are reindexed by the bijection `letQ`
   (`cinst_target_letQ_bij`: every letter is listed, `|lettersQ d| = d!·d = |Letter d|`).
4. **Liveness** (`cinst_target_live`, induction on the word along `Process.run`): on a dead word
   the `hRun` weight is `0`; on a live word with state `st`, the `hRun` weight is the `cRun` unary
   product, the `cRun` walk state is `.dart st.pred st.cur`, and `st.R = S \ (erased list)`.  The
   step: a missing slot or a slot outside `S` gives the unary `0` and a dead `Process.step`; a slot
   `x ∈ S` is accepted by `Process.step` iff `x ∈ st.R` iff `x` is not in the erased list, i.e. iff
   Engine A's pair factor is `1`; the new remaining set is
   `(R.erase cur) \ earlier = S \ (E ++ cur :: earlierL)`.
5. **Assembly**: `target I [cStart] = exInt I 0 s root []`, `lm q = mass d s · 1{live q}` and
   `mass d s · (d!·d)^s = 1`.

## Reuse

ENGINE-A `engaN_exInt_gram_rep.lean`: the proof pattern of the private `exInt_eq_wsum` (step 3)
and of `sum_cons_word`; `CriticalCounting.Walks.HardCore.sum_snoc` (Hist.lean; the `Fin.snocEquiv`
reindexing, adapted to `Letter d`); `citnN_kcol_split.lean`: the pattern of
`kcol_split_mem_earlierL` and `kcol_split_cStep_{none,notS,S}` (stated there for `wSpec`, here
for a general `CSpec`); `DirectedProblem.mem_earlier`, `DirectedProblem.step` (Process.lean);
`KEnum.mem_lettersQ`, `KEnum.length_lettersQ` (klakitDefsEnum).  Mathlib/core: `Fin.snocEquiv`,
`Fin.cons_snoc_eq_snoc_cons`, `Fin.cons_self_tail`, `Fin.tail_cons`, `Fin.cons_zero`,
`Fintype.sum_prod_type`, `Fintype.bijective_iff_surjective_and_card`,
`Function.Bijective.sum_comp`, `Fintype.card_perm`, `Fintype.card_prod`, `List.mem_iff_get`,
`Finset.sum_div`, `Finset.mul_sum`, `Rat.cast_sum`, `Option.bind_some`, `Finset.mem_sdiff`,
`Finset.mem_erase`.

The hypothesis `1 ≤ d` is used only for `nL d = d!·d ≠ 0`; `[Fintype V]` is part of the frozen
type but not used by the proof.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum

section CinstTarget

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ### Letters -/

/-- The letter indexing `letQ : Fin (nL d) → Letter d` is a bijection. -/
theorem cinst_target_letQ_bij (d : ℕ) : Function.Bijective (letQ (d := d)) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun ℓ => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_lettersQ d ℓ)
    exact ⟨i, hi⟩
  · simp [nL, length_lettersQ, Fintype.card_perm, Fintype.card_prod]

/-- Reindexing a sum over the letter indices of `cInst` by `letQ`. -/
theorem cinst_target_sum_letQ {M : Type*} [AddCommMonoid M] (f : Letter d → M) :
    ∑ ℓ : Fin (nL d), f (letQ ℓ) = ∑ ℓ : Letter d, f ℓ :=
  (cinst_target_letQ_bij d).sum_comp f

/-- Splitting a word of length `t + 1` into its oldest letter (the last index) and the rest
(adapted from `CriticalCounting.Walks.HardCore.sum_snoc`). -/
theorem cinst_target_sum_snoc {M : Type*} [AddCommMonoid M] {t : ℕ} (f : Word d (t + 1) → M) :
    ∑ q : Word d (t + 1), f q = ∑ ℓ : Letter d, ∑ q : Word d t, f (Fin.snoc q ℓ) := by
  rw [← (Fin.snocEquiv fun _ => Letter d).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### The run with Engine A's pair factor -/

/-- **The run of the counter automaton with Engine A's pair factor**, from the automaton state
`u`, the erased list `E` and the weight `w`, on a word `q` (most recent letter first): final
state, accumulated erased list, and `w` times the product over the moves of the unary weight,
replaced by `0` when the move's arrival lies in the erased list accumulated before it. -/
def cinst_target_hRun (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (E : List V) (w : ℚ) : {m : ℕ} → Word d m → CSt V cs.J K × List V × ℚ
  | 0, _ => (u, E, w)
  | _ + 1, q =>
    let R := cinst_target_hRun P cs K u E w (Fin.tail q)
    let st := cStep P cs K R.1 (q 0)
    (st.1, R.2.1 ++ st.2.2.1, R.2.2 * (if hit st.2.1 R.2.1 then 0 else st.2.2.2))

theorem cinst_target_hRun_zero (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ)
    (u : CSt V cs.J K) (E : List V) (w : ℚ) (q : Word d 0) :
    cinst_target_hRun P cs K u E w q = (u, E, w) := rfl

theorem cinst_target_hRun_succ (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ)
    (u : CSt V cs.J K) (E : List V) (w : ℚ) {m : ℕ} (q : Word d (m + 1)) :
    cinst_target_hRun P cs K u E w q =
      ((cStep P cs K (cinst_target_hRun P cs K u E w (Fin.tail q)).1 (q 0)).1,
        (cinst_target_hRun P cs K u E w (Fin.tail q)).2.1 ++
          (cStep P cs K (cinst_target_hRun P cs K u E w (Fin.tail q)).1 (q 0)).2.2.1,
        (cinst_target_hRun P cs K u E w (Fin.tail q)).2.2 *
          (if hit (cStep P cs K (cinst_target_hRun P cs K u E w (Fin.tail q)).1 (q 0)).2.1
              (cinst_target_hRun P cs K u E w (Fin.tail q)).2.1 then 0
            else (cStep P cs K (cinst_target_hRun P cs K u E w (Fin.tail q)).1 (q 0)).2.2.2)) :=
  rfl

theorem cinst_target_cRun_succ (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) {m : ℕ}
    (q : Word d (m + 1)) :
    cRun P cs K q =
      ((cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).1,
        (cRun P cs K (Fin.tail q)).2.1 ++ (cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).2.2.1,
        (cRun P cs K (Fin.tail q)).2.2 * (cStep P cs K (cRun P cs K (Fin.tail q)).1 (q 0)).2.2.2) :=
  rfl

/-- From `cStart`, the state and the erased list of the run with pair factors are those of
`cRun`. -/
theorem cinst_target_hRun_fst (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) :
    ∀ {m : ℕ} (q : Word d m),
      (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).1 = (cRun P cs K q).1 ∧
        (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).2.1 = (cRun P cs K q).2.1
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, q => by
    obtain ⟨h1, h2⟩ := cinst_target_hRun_fst P cs K (Fin.tail q)
    rw [cinst_target_hRun_succ, cinst_target_cRun_succ, h1, h2]
    exact ⟨rfl, rfl⟩

/-- **Snoc**: the first (oldest) move of a word is absorbed into the start data. -/
theorem cinst_target_hRun_snoc (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) :
    ∀ {m : ℕ} (u : CSt V cs.J K) (E : List V) (w : ℚ) (q : Word d m) (ℓ : Letter d),
      cinst_target_hRun P cs K u E w (Fin.snoc q ℓ : Word d (m + 1)) =
        cinst_target_hRun P cs K (cStep P cs K u ℓ).1 (E ++ (cStep P cs K u ℓ).2.2.1)
          (w * (if hit (cStep P cs K u ℓ).2.1 E then 0 else (cStep P cs K u ℓ).2.2.2)) q
  | 0, u, E, w, q, ℓ => by
    rw [cinst_target_hRun_succ, cinst_target_hRun_zero, cinst_target_hRun_zero]
    rfl
  | m + 1, u, E, w, q, ℓ => by
    have h1 : (Fin.snoc q ℓ : Word d (m + 2)) = Fin.cons (q 0) (Fin.snoc (Fin.tail q) ℓ) := by
      conv_lhs => rw [← Fin.cons_self_tail q]
      exact (Fin.cons_snoc_eq_snoc_cons _ _ _).symm
    rw [h1, cinst_target_hRun_succ, Fin.tail_cons, Fin.cons_zero, cinst_target_hRun_snoc P cs K,
      cinst_target_hRun_succ (q := q)]

/-! ### The word sum of the run is the exact integral -/

/-- **Unrolling `exInt`** for the counter instances (the pattern of ENGINE-A's `exInt_eq_wsum`). -/
theorem cinst_target_sum (hL : (nL d : ℚ) ≠ 0) (P : DirectedProblem V d) (cs : CSpec V d)
    (K s : ℕ) (fin : CSt V cs.J K → ℚ) :
    ∀ (r j : ℕ) (u : CSt V cs.J K) (E : List V) (w : ℚ),
      ∑ q : Word d r, (cinst_target_hRun P cs K u E w q).2.2 *
          fin (cinst_target_hRun P cs K u E w q).1 =
        w * (nL d : ℚ) ^ r * exInt (cInst P cs K s fin) j r u E
  | 0, j, u, E, w => by
    simp only [cinst_target_hRun_zero, Finset.univ_unique, Finset.sum_singleton, pow_zero,
      mul_one]
    rfl
  | r + 1, j, u, E, w => by
    rw [cinst_target_sum_snoc]
    simp only [cinst_target_hRun_snoc, cinst_target_sum hL P cs K s fin r (j + 1)]
    have hex : exInt (cInst P cs K s fin) j (r + 1) u E =
        (∑ ℓ : Letter d, (if hit (cStep P cs K u ℓ).2.1 E then 0 else (cStep P cs K u ℓ).2.2.2) *
          exInt (cInst P cs K s fin) (j + 1) r (cStep P cs K u ℓ).1
            (E ++ (cStep P cs K u ℓ).2.2.1)) / (nL d : ℚ) := by
      rw [← cinst_target_sum_letQ]
      rfl
    rw [hex, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [pow_succ]
    field_simp

/-! ### Liveness: the run with pair factors and `Process.run` -/

theorem cinst_target_mem_earlierL (P : DirectedProblem V d) (st : WalkState V) (ℓ : Letter d)
    (v : V) : v ∈ earlierL P st.pred st.cur ℓ ↔ v ∈ P.earlier st ℓ.1 ℓ.2 := by
  rw [P.mem_earlier]
  simp [earlierL, List.mem_filterMap]

theorem cinst_target_cStep_none (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (p : Option V)
    (c : V) (a b : Fin (cs.J + 2)) (t : Fin (K + 2)) (ℓ : Letter d)
    (h : P.slots c p (ℓ.1 ℓ.2) = none) :
    cStep P cs K (.dart p c, a, b, t) ℓ = ((.dead, a, b, t), none, [], 0) := by
  simp [cStep, h]

theorem cinst_target_cStep_notS (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (p : Option V)
    (c : V) (a b : Fin (cs.J + 2)) (t : Fin (K + 2)) (ℓ : Letter d) (x : V)
    (h : P.slots c p (ℓ.1 ℓ.2) = some x) (hx : x ∉ P.S) :
    cStep P cs K (.dart p c, a, b, t) ℓ = ((.dead, a, b, t), none, [], 0) := by
  simp [cStep, h, hx]

theorem cinst_target_cStep_S (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (p : Option V)
    (c : V) (a b : Fin (cs.J + 2)) (t : Fin (K + 2)) (ℓ : Letter d) (x : V)
    (h : P.slots c p (ℓ.1 ℓ.2) = some x) (hx : x ∈ P.S) :
    (cStep P cs K (.dart p c, a, b, t) ℓ).1.1 = .dart (some c) x ∧
      (cStep P cs K (.dart p c, a, b, t) ℓ).2.1 = some x ∧
      (cStep P cs K (.dart p c, a, b, t) ℓ).2.2.1 = c :: earlierL P p c ℓ := by
  simp [cStep, h, hx]

/-- **Liveness.** On a dead word the run with pair factors has weight `0`; on a live word with
state `st` its weight is the unary product of `cRun`, the walk state of `cRun` is the dart
`(st.pred, st.cur)`, and `st.R = S \ (erased list of cRun)`. -/
theorem cinst_target_live (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) :
    ∀ {m : ℕ} (q : Word d m),
      (P.run q = none → (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).2.2 = 0) ∧
      ∀ st, P.run q = some st →
        (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).2.2 = (cRun P cs K q).2.2 ∧
        (cRun P cs K q).1.1 = .dart st.pred st.cur ∧
        ∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ (cRun P cs K q).2.1
  | 0, q => by
    refine ⟨fun h => by simp [DirectedProblem.run] at h, fun st h => ?_⟩
    simp only [DirectedProblem.run, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun v => ?_⟩
    simp [cRun]
  | m + 1, q => by
    obtain ⟨ih0, ih1⟩ := cinst_target_live P cs K (Fin.tail q)
    obtain ⟨hf1, hf2⟩ := cinst_target_hRun_fst P cs K (Fin.tail q)
    have hrun : P.run q = (P.run (Fin.tail q)).bind (fun st => P.step st (q 0)) := rfl
    rw [cinst_target_hRun_succ, cinst_target_cRun_succ, hf1, hf2, hrun]
    generalize cRun P cs K (Fin.tail q) = A at ih1 ⊢
    generalize (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 (Fin.tail q)).2.2 = hw
      at ih0 ih1 ⊢
    generalize q 0 = ℓ
    cases hr : P.run (Fin.tail q) with
    | none =>
      rw [ih0 hr]
      simp
    | some st0 =>
      obtain ⟨hw1, hA1, hR⟩ := ih1 st0 hr
      rcases A with ⟨⟨ws, a, b, t⟩, E', w'⟩
      simp only at hA1 hw1 hR
      subst hA1 hw1
      simp only [Option.bind_some]
      cases hsl : P.slots st0.cur st0.pred (ℓ.1 ℓ.2) with
      | none =>
        have hst : P.step st0 ℓ = none := by simp [DirectedProblem.step, hsl]
        rw [hst, cinst_target_cStep_none P cs K _ _ a b t ℓ hsl]
        simp [hit]
      | some x =>
        by_cases hxS : x ∈ P.S
        · obtain ⟨c1, c2, c3⟩ := cinst_target_cStep_S P cs K _ _ a b t ℓ x hsl hxS
          by_cases hxE : x ∈ E'
          · have hxR : x ∉ st0.R := fun h => ((hR x).1 h).2 hxE
            have hst : P.step st0 ℓ = none := by simp [DirectedProblem.step, hsl, hxR]
            rw [hst, c2]
            simp [hit, hxE]
          · have hxR : x ∈ st0.R := (hR x).2 ⟨hxS, hxE⟩
            have hst : P.step st0 ℓ =
                some ⟨(st0.R.erase st0.cur) \ P.earlier st0 ℓ.1 ℓ.2, x, some st0.cur⟩ := by
              simp [DirectedProblem.step, hsl, hxR]
            rw [hst]
            refine ⟨fun h => by simp at h, fun st h => ?_⟩
            obtain rfl := (Option.some.inj h).symm
            refine ⟨by simp [c2, hit, hxE], c1, fun v => ?_⟩
            simp only [c3, Finset.mem_sdiff, Finset.mem_erase, hR, List.mem_append,
              List.mem_cons, ← cinst_target_mem_earlierL]
            tauto
        · have hxR : x ∉ st0.R := fun h => hxS ((hR x).1 h).1
          have hst : P.step st0 ℓ = none := by simp [DirectedProblem.step, hsl, hxR]
          rw [hst, cinst_target_cStep_notS P cs K _ _ a b t ℓ x hsl hxS]
          simp [hit]

end CinstTarget

/-! ### The node -/

section Main

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Node CN-F0 (the Engine-A target of a counter instance is a live word sum; v1 sub-node of
CN-F1, CN-F2, CN-F3).**  Source (§5.3, Setting): "`live(w) = Π_j c_j(u_j,ℓ_j) · Π_{i<j} 1{y_j ∉
ε_i}` … Weights: unary `a_j(u,ℓ) ∈ [−1,1]` and a final weight `f(u_s) ∈ [−1,1]`. Target:
`T = Σ_w mass_s live(w) Π_j a_j f(u_s)`."  For the instances `cInst` of CIT-N, started at
`cStart`: the automaton's liveness (`cStep` alive and every arrival outside the erased sets of the
earlier moves) is `P.live` (`lm`), and `cRun` gives the unary product and the final state. -/
theorem cinst_target_proof (hd : 1 ≤ d) (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ)
    (fin : CSt V cs.J K → ℚ) :
    (target (cInst P cs K s fin) [cStart P cs.J K] : ℝ) =
      ∑ q : Word d s, lm P q * ((cRun P cs K q).2.2 : ℝ) * (fin (cRun P cs K q).1 : ℝ) := by
  have hLn : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
  have hL : (nL d : ℚ) ≠ 0 := by
    rw [nL, length_lettersQ]
    exact_mod_cast hLn.ne'
  have htarget : target (cInst P cs K s fin) [cStart P cs.J K] =
      exInt (cInst P cs K s fin) 0 s (cStart P cs.J K).u [] := by
    show ([cStart P cs.J K].map fun c => c.m * c.w * exInt (cInst P cs K s fin) 0 s c.u c.E).sum
      = _
    simp [cStart]
  have hsum := cinst_target_sum hL P cs K s fin s 0 (cStart P cs.J K).u [] 1
  have hterm : ∀ q : Word d s,
      lm P q * ((cRun P cs K q).2.2 : ℝ) * (fin (cRun P cs K q).1 : ℝ) =
        mass d s * (((cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).2.2 *
          fin (cinst_target_hRun P cs K (cStart P cs.J K).u [] 1 q).1 : ℚ) : ℝ) := by
    intro q
    obtain ⟨h1, -⟩ := cinst_target_hRun_fst P cs K q
    obtain ⟨hdead, hlive⟩ := cinst_target_live P cs K q
    rw [h1]
    cases hr : P.run q with
    | none =>
      have hnl : ¬ P.live q := by simp [DirectedProblem.live, hr]
      rw [hdead hr]
      simp [lm, hnl]
    | some st =>
      have hl : P.live q := by simp [DirectedProblem.live, hr]
      rw [(hlive st hr).1]
      simp only [lm, if_pos hl]
      push_cast
      ring
  rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.mul_sum, ← Rat.cast_sum, hsum, htarget]
  have hm : mass d s * (nL d : ℝ) ^ s = 1 := by
    rw [mass, nL, length_lettersQ, ← mul_pow,
      inv_mul_cancel₀ (by exact_mod_cast hLn.ne'), one_pow]
  push_cast
  rw [one_mul, ← mul_assoc, hm, one_mul]

/-- The frozen type. -/
theorem cinst_target : P_cinst_target := by
  intro V _ _ d hd P cs K s fin
  exact cinst_target_proof hd P cs K s fin

end Main

end CritFPTAS.CITN.N
