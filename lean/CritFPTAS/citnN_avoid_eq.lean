import CritFPTAS.citnDefsNodes

/-!
# citn node `avoid_eq` (Node CN-B0: the avoidance dynamic program is the avoidance probability)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:332`, theorem `CritFPTAS.CITN.avoid_eq` (v1); its
type is `P_avoid_eq` (`citnDefsNodes.lean:478`).  Proved here as `N.avoid_eq_proof` (the frozen
binders written out verbatim) and as `N.avoid_eq : P_avoid_eq`.  No other node is assumed
(`may_assume` empty); no hypothesis is added.

Source (contact.md §5.3, Corollary 3): "the **exact** Gram `⟨Φ_j(p),Φ_j(p')⟩ =
w(p)w(p')·Pr_x[x avoids E(p) ∪ E(p')]` … The probability is the avoidance dynamic program
`h_s ≡ 1`, `h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))`, with dead or missing
arrivals counted as avoiding."

## Proof

Write `I = wInst P` (letters `Fin (nL d)`, read through `letQ`), `c = (nL d)⁻¹`, and
`ev row g = Σ_{(v,m) ∈ row} m · g(v)` for a weighted row.
1. **One step is the backward transfer.**  `ev (avoidStep I F row) g = ev row (T g)` with
   `T g v = |L|^{-1} Σ_ℓ 1{¬ hit (arr v ℓ) F} · g (next v ℓ)`: merging preserves `ev`
   (`sum_groupK`), and the `flatMap` over the moves of each weighted state gives `m · T g v`
   (`avEv_mergeR`, `avEv_avoidMove`, `avEv_avoidStep`, adapted from ENGINE-A's private
   `ev_mergeR`, `ev_flatMap`, `ev_avoidMove` in `engaN_exInt_gram_rep.lean`).
2. **Forward induction along `aRun`** (`avoid_eq_ev_row`): for every `g`,
   `ev (avoidRow I F (u,0,0,0) r) g = Σ_{x : Word d r} c^r · α(x) · g((aRun P u x).1, 0, 0, 0)`.
   Words store the most recent letter at index `0`, and `aRun` on `Fin.cons a y` is one more
   `cStep` from the end state of `y`; so the forward recursion of `avoidRow` matches the word
   recursion directly (no reversal).  In the step:
   * the plain walk keeps its counters and tracker at `0`: `cStep P wSpec 0 (v,0,0,0) ℓ` has state
     `(·, 0, 0, 0)` (`avoid_eq_wstep`: `capInc a false = a`, `trkStep [] = (true, t)`), so the
     instance's `next` is the walk step of `aRun`;
   * the crossing factor of `Fin.cons a y` is that of `y` times `1{¬ hit (arrival) F}`
     (`avoid_eq_aQ_cons`: `List.all_append`; a missing arrival `none` never hits, matching
     `Option.toList none = []`);
   * the letter sum `Σ_{ℓ : Fin (nL d)} f (letQ ℓ) = Σ_{a : Letter d} f a`, because `letQ` is a
     bijection (`avoid_eq_letQ_bij`: surjective by `mem_lettersQ`, and
     `nL d = d!·d = |Letter d|` by `length_lettersQ`, `Fintype.card_perm`).
3. **Conclusion.**  `avoid = ev · 1`; cast to `ℝ`, `c^r = mass d r` (`nL d = d!·d`) and the
   rational crossing factor casts to `alphaE`.  The hypothesis `1 ≤ d` is not needed (for `d = 0`
   both sides are `1` at `r = 0` and `0` otherwise).

## Reuse

`CriticalCounting.Walks.HardCore.Sample.sum_groupK` (merged rows; as in ENGINE-A).  Adapted
(copied, since private in `engaN_exInt_gram_rep.lean`): `ev_mergeR` (as `avEv_mergeR`),
`ev_avoidMove` (as `avEv_avoidMove`), `sum_map_flatMap'`, `sum_finRange'`, `sum_cons_word`
(generalized to any letter type, as `avoid_eq_sum_cons`); the ENGINE-A backward recursion
`bw`/`bw_one` is replaced by a forward induction that matches `aRun`.  `CritFPTAS.KEnum.mem_lettersQ`,
`CritFPTAS.KEnum.length_lettersQ` (klakitDefsEnum).  Mathlib: `Fintype.bijective_iff_surjective_and_card`,
`Function.Bijective.sum_comp`, `List.mem_iff_get`, `Fintype.card_perm`, `Fin.consEquiv`,
`Fintype.sum_prod_type`, `Finset.sum_comm`, `Finset.sum_div`, `Finset.mul_sum`, `List.all_append`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum
open CriticalCounting.Walks.HardCore.Sample (sum_groupK)

section AvoidEq

/-! ### Generic sums -/

private theorem avoid_eq_sum_cons {α : Type} [Fintype α] {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (r + 1) → α) → M) :
    ∑ x, f x = ∑ a : α, ∑ y : Fin r → α, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem avoid_eq_sum_map_flatMap {γ δ M : Type*} [AddCommMonoid M] (L : List γ)
    (F : γ → List δ) (h : δ → M) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

private theorem avoid_eq_sum_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

/-! ### The avoidance program as a linear functional (generic instance) -/

variable {U X : Type} [DecidableEq X]

/-- The linear functional `g ↦ Σ m · g(state)` of a weighted row. -/
private def avEv (l : List (U × ℚ)) (g : U → ℚ) : ℚ := (l.map fun p => p.2 * g p.1).sum

private theorem avEv_mergeR [DecidableEq U] (l : List (U × ℚ)) (g : U → ℚ) :
    avEv (mergeR l) g = avEv l g := by
  have := sum_groupK l (fun a (x : ℚ) => x * g a)
  unfold avEv
  rw [← this, mergeR, List.map_map]
  congr 1
  refine List.map_congr_left fun aL _ => ?_
  simp [List.sum_map_mul_right]

/-- The backward transfer of one raw step killed on hitting `F`. -/
private def avTr (I : Inst U X) (F : List X) (g : U → ℚ) (v : U) : ℚ :=
  (∑ ℓ : Fin I.L, if hit (I.arr v ℓ) F then 0 else g (I.next v ℓ)) / I.L

private theorem avEv_avoidMove (I : Inst U X) (F : List X) (p : U × ℚ) (g : U → ℚ) :
    avEv (avoidMove I F p) g = p.2 * avTr I F g p.1 := by
  unfold avEv avoidMove avTr
  rw [avoid_eq_sum_map_flatMap, avoid_eq_sum_finRange, mul_div_assoc', Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

private theorem avEv_avoidStep [DecidableEq U] (I : Inst U X) (F : List X) (row : List (U × ℚ))
    (g : U → ℚ) : avEv (avoidStep I F row) g = avEv row (avTr I F g) := by
  rw [avoidStep, avEv_mergeR]
  unfold avEv
  rw [avoid_eq_sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact avEv_avoidMove I F p g

end AvoidEq

section AvoidEqWalk

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ### Letters -/

private theorem avoid_eq_letQ_bij (d : ℕ) : Function.Bijective (letQ : Fin (nL d) → Letter d) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_lettersQ d a)
    exact ⟨i, hi⟩
  · simp [nL, length_lettersQ, Fintype.card_perm]

private theorem avoid_eq_sum_letQ {M : Type*} [AddCommMonoid M] (f : Letter d → M) :
    ∑ ℓ : Fin (nL d), f (letQ ℓ) = ∑ a, f a :=
  (avoid_eq_letQ_bij d).sum_comp f

/-! ### The plain walk automaton -/

private theorem avoid_eq_wstep (P : DirectedProblem V d) (v : WSt V) (ℓ : Letter d) :
    (cStep P wSpec 0 (v, 0, 0, 0) ℓ).1 = ((cStep P wSpec 0 (v, 0, 0, 0) ℓ).1.1, 0, 0, 0) := by
  unfold cStep
  rcases v with _ | ⟨p, c⟩
  · rfl
  · dsimp only
    split
    · rfl
    · split_ifs <;> rfl

private theorem avoid_eq_aRun_fst (P : DirectedProblem V d) (u : WSt V) {m : ℕ} (a : Letter d)
    (y : Word d m) :
    (aRun P u (Fin.cons a y : Word d (m + 1))).1 = (cStep P wSpec 0 ((aRun P u y).1, 0, 0, 0) a).1.1 := by
  simp [aRun]

private theorem avoid_eq_aRun_arr (P : DirectedProblem V d) (u : WSt V) {m : ℕ} (a : Letter d)
    (y : Word d m) :
    (aRun P u (Fin.cons a y : Word d (m + 1))).2.2.1 =
      (aRun P u y).2.2.1 ++ (cStep P wSpec 0 ((aRun P u y).1, 0, 0, 0) a).2.1.toList := by
  simp [aRun]

/-! ### The word-sum form of the avoidance program of the plain walk -/

/-- The rational crossing factor (cast to `alphaE`). -/
private def avoid_eq_aQ (P : DirectedProblem V d) (F : List V) (u : WSt V) {m : ℕ} (x : Word d m) :
    ℚ :=
  if (aRun P u x).2.2.1.all (fun y => !decide (y ∈ F)) then 1 else 0

private theorem avoid_eq_aQ_cons (P : DirectedProblem V d) (F : List V) (u : WSt V) {m : ℕ}
    (a : Letter d) (y : Word d m) :
    avoid_eq_aQ P F u (Fin.cons a y : Word d (m + 1)) = avoid_eq_aQ P F u y *
      (if hit (cStep P wSpec 0 ((aRun P u y).1, 0, 0, 0) a).2.1 F then 0 else 1) := by
  unfold avoid_eq_aQ
  rw [avoid_eq_aRun_arr, List.all_append]
  rcases (cStep P wSpec 0 ((aRun P u y).1, 0, 0, 0) a).2.1 with _ | z
  · simp [hit]
  · by_cases hz : z ∈ F <;> simp [hit, hz]

/-- The plain-walk instance keeps its counters and tracker at `0`. -/
private theorem avoid_eq_wnext (P : DirectedProblem V d) (v : WSt V) (ℓ : Fin (wInst P).L) :
    (wInst P).next (v, 0, 0, 0) ℓ = (((wInst P).next (v, 0, 0, 0) ℓ).1, 0, 0, 0) :=
  avoid_eq_wstep P v (letQ ℓ)

private theorem avoid_eq_aRun_fst' (P : DirectedProblem V d) (u : WSt V) {m : ℕ}
    (ℓ : Fin (wInst P).L) (y : Word d m) :
    (aRun P u (Fin.cons (letQ ℓ) y : Word d (m + 1))).1 =
      ((wInst P).next ((aRun P u y).1, 0, 0, 0) ℓ).1 :=
  avoid_eq_aRun_fst P u (letQ ℓ) y

private theorem avoid_eq_aQ_cons' (P : DirectedProblem V d) (F : List V) (u : WSt V) {m : ℕ}
    (ℓ : Fin (wInst P).L) (y : Word d m) :
    avoid_eq_aQ P F u (Fin.cons (letQ ℓ) y : Word d (m + 1)) = avoid_eq_aQ P F u y *
      (if hit ((wInst P).arr ((aRun P u y).1, 0, 0, 0) ℓ) F then 0 else 1) :=
  avoid_eq_aQ_cons P F u (letQ ℓ) y

private theorem avoid_eq_ev_row (P : DirectedProblem V d) (F : List V) (u : WSt V) :
    ∀ (r : ℕ) (g : CSt V 0 0 → ℚ), avEv (avoidRow (wInst P) F (u, 0, 0, 0) r) g =
      ∑ x : Word d r, ((nL d : ℚ)⁻¹) ^ r * avoid_eq_aQ P F u x * g ((aRun P u x).1, 0, 0, 0)
  | 0, g => by simp [avEv, avoidRow, avoid_eq_aQ, aRun]
  | r + 1, g => by
    show avEv (avoidStep (wInst P) F (avoidRow (wInst P) F (u, 0, 0, 0) r)) g = _
    rw [avEv_avoidStep, avoid_eq_ev_row P F u r, avoid_eq_sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← avoid_eq_sum_letQ]
    unfold avTr
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hL : ((wInst P).L : ℚ) = (nL d : ℚ) := rfl
    rw [avoid_eq_aQ_cons', avoid_eq_aRun_fst', ← avoid_eq_wnext P (aRun P u y).1 ℓ, hL]
    split_ifs
    · simp
    · ring

end AvoidEqWalk

section AvoidEqMain

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

set_option linter.unusedVariables false in
/-- **Node CN-B0 (the avoidance dynamic program is the avoidance probability; v1 sub-node of
CN-B2).**  Source (§5.3, Corollary 3): "the **exact** Gram `⟨Φ_j(p),Φ_j(p')⟩ =
w(p)w(p')·Pr_x[x avoids E(p) ∪ E(p')]` … The probability is the avoidance dynamic program
`h_s ≡ 1`, `h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))`, with dead or missing
arrivals counted as avoiding."  The frozen statement (`CITNNodes.lean`, `CritFPTAS.CITN.avoid_eq`),
verbatim. -/
theorem avoid_eq_proof (hd : 1 ≤ d) (P : DirectedProblem V d) (F : List V) (u : WSt V) (r : ℕ) :
    (avoid (wInst P) F (u, 0, 0, 0) r : ℝ) = ∑ x : Word d r, mass d r * alphaE P F u x := by
  have h1 : avoid (wInst P) F (u, 0, 0, 0) r = avEv (avoidRow (wInst P) F (u, 0, 0, 0) r)
      (fun _ => 1) := by
    simp [avoid, avEv]
  rw [h1, avoid_eq_ev_row]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm : mass d r = ((nL d : ℝ))⁻¹ ^ r := by
    simp [mass, nL, length_lettersQ]
  have ha : ((avoid_eq_aQ P F u x : ℚ) : ℝ) = alphaE P F u x := by
    unfold avoid_eq_aQ alphaE
    split_ifs <;> simp
  rw [hm, ha, mul_one]

end AvoidEqMain

/-- **Node CN-B0 `avoid_eq`**, as the frozen proposition. -/
theorem avoid_eq : P_avoid_eq := @avoid_eq_proof

example : P_avoid_eq := @avoid_eq_proof

end CritFPTAS.CITN.N
