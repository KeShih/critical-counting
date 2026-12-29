import CritFPTAS.engaDefsEng

/-!
# enga node `avoidM_time_le` (Node E-T-AVOID: time of the avoidance program)

Frozen statement: `lean/CritFPTAS/EngANodes.lean:199`, theorem `CritFPTAS.EngA.avoidM_time_le`
(v1 sub-node E-T-AVOID); its type is `P_avoidM_time_le` (`engaDefsEng.lean:168`). Proved here as
`N.avoidM_time_le : P_engAM_vals → P_avoidRow_inv → P_avoidM_time_le` (the two assumed nodes are
in its `may_assume` list), and restated verbatim as `N.avoidM_time_le_proof`.

Source (contact.md §5.9): "Engine A: at most `s` cuts × `|darts|·|Ξ|` states × `(M_A|L|(d+2))²`
Gram entries per state × an `O(s·N_D·|L|)` dynamic program."

## Proof

`C = 20`. Write `n = |U|`, `N = r + L + n + |F| + cI + ceU + ceX + 2 ≥ 2`.

* **Rows.** The mirror's row `k` is `avoidRow I F u k` (`engAM_vals`, first clause). By
  `avoidRow_inv` it has `≤ n` entries, each on the grid `1/L^k` with modulus `≤ 1`.
* **One step** (`avoidM_time_le_step`, after `HCMarkov.mstepM_time_le`). From a row of `≤ n`
  entries on a grid `1/D` (`D > 0` when `L > 0`), with a size cap `S`:
  - `flatMapL` of `avoidMoveM`: per entry `L` letters, each `cI` (arrival) + `anyL` over `F`
    (`|F|(ceX+1)+1`) + `cI` (next) + one `divQ` (`≤ (2S+1)²`, `opQ_le`);
  - `groupKL ceU` on `≤ n·L` moves (`groupKL_time_le`);
  - the group sums by `sumL_time_grid`: a group entry is a move `p.2/L` (`mem_groupK`), on the
    grid `1/(D·L)` (`OnGrid.div_nat`), and a group has `≤ n·L` entries.
  The step costs `≤ tStep n L |F| cI ceU ceX S` (an explicit polynomial). If `L = 0` there are no
  letters and no moves (the per-letter bound gets `0 < L` from the letter, `Fin.pos`).
* **Size cap.** `S = n·L + 2·r·L + n + L + 3` bounds `gsz (L^k) 1`, `sizeQ L`,
  `gsz (L^k·L) (n·L)` (`k + 1 ≤ r`) and `gsz (L^r) n` (`size_pow_le`, `size_mul_le`,
  `size_le_self`).
* **Final sum** over the last row by `sumL_time_grid` on the grid `1/L^r`; if `L^r = 0` then
  `L = 0`, `r ≥ 1`, and the row is empty (`avoidM_time_le_row_nil`).
* **Polynomial.** `r·tStep + n(2S+1)² ≤ N·tStep(N,…,N,5N²) + N(10N²+1)² ≤ 512·N⁹ ≤ N¹⁸ ≤ N²⁰`
  (monotonicity by `gcongr`; the one-variable inequality by `nlinarith` with `N^i ≤ N^9`).

## Reuse

Previous project: `CriticalCounting.Walks.Cost.flatMapL_time`, `flatMapL_time_le`,
`flatMapL_val`, `anyL_time_le`, `groupKL_val`, `groupKL_time_le`, `mapL_time_le_mem`,
`sumL_time_grid`, `hc_sum_map_le_mul`, `gsz`, `gsz_mono`, `opQ_le`, `OnGrid.sizeQ_le`,
`OnGrid.div_nat`; `CriticalCounting.Ising.Cost.time_bind`, `val_bind`, `time_pure`,
`time_charge`, `val_charge`, `sizeQ_natCast`, `size_le_self`, `size_pow_le`, `size_mul_le`;
`CriticalCounting.Walks.HardCore.Sample.groupK`, `mem_groupK`, `length_mem_groupK_le`. The
template is `CriticalCounting.Walks.Cost.mstepM_time_le` (`Walks/Cost/HCMarkov.lean:148`), whose
proof structure (moves, grouping, grid sums) is followed. Mathlib/core: `List.mem_flatMap`,
`List.length_flatMap`, `List.length_finRange`, `List.dedup_sublist`, `Fin.pos`, `pow_pos`,
`Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`.
-/

namespace CritFPTAS.EngA.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA
open CriticalCounting.Walks.HardCore.Sample (groupK mem_groupK length_mem_groupK_le)

section Helpers

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- Time of the crossing test. -/
private theorem avoidM_time_le_hitM (ceX : ℕ) (a : Option X) (F : List X) :
    (hitM ceX a F).time ≤ F.length * (ceX + 1) + 1 := by
  cases a with
  | none => simp [hitM]
  | some x => exact anyL_time_le (eqC ceX x) (c := ceX) (fun _ => le_rfl) F

omit [DecidableEq U] in
/-- The moves of one entry have value `p.2 / Lq` (and then `0 < L`). -/
private theorem avoidM_time_le_mem_move (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceX : ℕ) (Lq : ℚ) (F : List X) (p q : U × ℚ)
    (hq : q ∈ (avoidMoveM I nextM arrM ceX Lq F p).val) : q.2 = p.2 / Lq ∧ 0 < I.L := by
  unfold avoidMoveM at hq
  rw [flatMapL_val] at hq
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_flatMap.mp hq
  simp only [val_bind] at hℓ
  split_ifs at hℓ
  · simp at hℓ
  · simp only [val_bind, divQ, val_charge, val_pure, List.mem_singleton] at hℓ
    subst hℓ
    exact ⟨rfl, ℓ.pos⟩

omit [DecidableEq U] in
/-- One entry has at most `L` moves. -/
private theorem avoidM_time_le_len_move (I : Inst U X) (nextM : U → Fin I.L → TimeM U)
    (arrM : U → Fin I.L → TimeM (Option X)) (ceX : ℕ) (Lq : ℚ) (F : List X) (p : U × ℚ) :
    (avoidMoveM I nextM arrM ceX Lq F p).val.length ≤ I.L := by
  unfold avoidMoveM
  rw [flatMapL_val, List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) fun ℓ _ => ?_).trans
    (by rw [List.length_finRange, Nat.mul_one])
  simp only [val_bind]
  split_ifs <;> simp [divQ]

omit [DecidableEq U] in
/-- Time of the moves of one entry. -/
private theorem avoidM_time_le_move (I : Inst U X) (IM : InstM I) (cI : ℕ)
    (hIM : IM.Honest cI) (F : List X) (p : U × ℚ) (S : ℕ) (hp : 0 < I.L → sizeQ p.2 ≤ S)
    (hLq : sizeQ (I.L : ℚ) ≤ S) :
    (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).time ≤
      I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1 := by
  unfold avoidMoveM
  refine le_trans (flatMapL_time_le _
    (c := 2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2) (fun ℓ => ?_) _)
    (by rw [List.length_finRange])
  simp only [time_bind]
  have h1 := hIM.arr_time p.1 ℓ
  have h2 := avoidM_time_le_hitM IM.ceX (IM.arrM p.1 ℓ).val F
  split_ifs
  · simp only [time_pure]; omega
  · simp only [time_bind, divQ, time_charge, time_pure]
    have h3 := hIM.next_time p.1 ℓ
    have h4 := opQ_le (hp ℓ.pos) hLq
    omega

/-- The rows after the first are empty when there are no letters. -/
private theorem avoidM_time_le_row_nil (I : Inst U X) (F : List X) (u : U) (k : ℕ)
    (hL : I.L = 0) : avoidRow I F u (k + 1) = [] := by
  have hfr : List.finRange I.L = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, hL])
  have h1 : avoidMove I F = fun _ => [] := by
    funext p; simp [avoidMove, hfr]
  show mergeR ((avoidRow I F u k).flatMap (avoidMove I F)) = []
  rw [h1]
  simp [mergeR, groupK]

end Helpers

/-- The time bound of one step of the avoidance program from a row of `≤ n` entries (`L`
letters, `f = |F|`, size cap `S`). -/
def avoidM_time_le_tStep (n L f cI ceU ceX S : ℕ) : ℕ :=
  n * (L * (2 * cI + f * (ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1 + 1) + 1 +
    3 * (n * L + 1) ^ 2 * (ceU + 2) + n * L * (n * L * (2 * S + 1) ^ 2 + 1) + 1

section Step

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- **One step of the avoidance program** (after `HCMarkov.mstepM_time_le`). -/
private theorem avoidM_time_le_step (I : Inst U X) (IM : InstM I) (cI : ℕ)
    (hIM : IM.Honest cI) (F : List X) (row : List (U × ℚ)) (D n S : ℕ)
    (hg : 0 < I.L → 0 < D ∧ ∀ p ∈ row, OnGrid D 1 p.2) (hn : row.length ≤ n)
    (hS1 : gsz D 1 ≤ S) (hLq : sizeQ (I.L : ℚ) ≤ S) (hS3 : gsz (D * I.L) (n * I.L) ≤ S) :
    (avoidStepM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F row).time ≤
      avoidM_time_le_tStep n I.L F.length cI IM.ceU IM.ceX S := by
  simp only [avoidStepM, mergeRM, time_bind, flatMapL_val]
  -- the moves
  have h1 : (flatMapL (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F) row).time ≤
      n * (I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1 + 1) + 1 := by
    rw [flatMapL_time]
    have hc : ∀ p ∈ row, (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).time ≤
        I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1 := fun p hp =>
      avoidM_time_le_move I IM cI hIM F p S
        (fun hL => (((hg hL).2 p hp).sizeQ_le (hg hL).1).trans hS1) hLq
    have h4 := hc_sum_map_le_mul row _ hc
    have h5 := Nat.mul_le_mul_right
      (I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1) hn
    have e : n * (I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1 + 1) =
        n * (I.L * (2 * cI + F.length * (IM.ceX + 1) + 1 + (2 * S + 1) ^ 2 + 1) + 1) + n := by
      ring
    omega
  -- the moves as a list
  have hfl_len : (row.flatMap fun p =>
      (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).val).length ≤ n * I.L := by
    rw [List.length_flatMap]
    exact (hc_sum_map_le_mul row _ fun p _ =>
      avoidM_time_le_len_move I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).trans
      (Nat.mul_le_mul_right _ hn)
  generalize hfl : (row.flatMap fun p =>
      (avoidMoveM I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p).val) = fl at hfl_len ⊢
  -- the grouping
  have h2 : (groupKL IM.ceU fl).time ≤ 3 * (n * I.L + 1) ^ 2 * (IM.ceU + 2) := by
    refine (groupKL_time_le IM.ceU fl).trans ?_
    gcongr
  -- the group sums
  have hG : (groupKL IM.ceU fl).val = groupK fl := groupKL_val IM.ceU fl
  rw [hG]
  have hGlen : (groupK fl).length ≤ n * I.L := by
    have : (groupK fl).length = (fl.map Prod.fst).dedup.length := by simp [groupK]
    rw [this]
    exact ((List.dedup_sublist _).length_le.trans (by simp)).trans hfl_len
  have h3 := mapL_time_le_mem (fun aL : U × List ℚ => (do
      let s ← sumL (fun x => pure x) aL.2
      pure (aL.1, s) : TimeM (U × ℚ))) (groupK fl) (c := n * I.L * (2 * S + 1) ^ 2)
    (fun aL haL => by
      simp only [time_bind, time_pure, add_zero]
      by_cases hL : 0 < I.L
      swap
      · have h0 : fl = [] := List.eq_nil_of_length_eq_zero (by
          have : I.L = 0 := by omega
          rw [this, Nat.mul_zero] at hfl_len; omega)
        rw [h0] at haL; simp [groupK] at haL
      have hD := (hg hL).1
      have hmem : ∀ y ∈ aL.2, OnGrid (D * I.L) 1 (pure y : TimeM ℚ).val := by
        intro y hy
        have hq := mem_groupK haL y hy
        rw [← hfl] at hq
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
        obtain ⟨e, -⟩ := avoidM_time_le_mem_move I IM.nextM IM.arrM IM.ceX (I.L : ℚ) F p _ hqp
        show OnGrid (D * I.L) 1 y
        simp only at e
        rw [e]
        exact ((hg hL).2 p hp).div_nat hL
      have hlen : aL.2.length ≤ n * I.L := (length_mem_groupK_le haL).trans hfl_len
      refine (sumL_time_grid (fun x => (pure x : TimeM ℚ)) aL.2 (Nat.mul_pos hD hL) (c := 0)
        (fun _ _ => le_rfl) hmem).trans ?_
      rw [zero_add]
      refine Nat.mul_le_mul hlen (Nat.pow_le_pow_left ?_ 2)
      have : gsz (D * I.L) (aL.2.length * 1) ≤ gsz (D * I.L) (n * I.L) :=
        gsz_mono le_rfl (by rw [Nat.mul_one]; exact hlen)
      omega)
  have h3' := h3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hGlen) 1)
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 h3')) ?_
  unfold avoidM_time_le_tStep
  omega

end Step

/-- The polynomial bound of the step bound at the common base `N`. -/
private theorem avoidM_time_le_poly (N : ℕ) (hN : 2 ≤ N) :
    N * avoidM_time_le_tStep N N N N N N (5 * N ^ 2) + N * (2 * (5 * N ^ 2) + 1) ^ 2 ≤
      512 * N ^ 9 := by
  unfold avoidM_time_le_tStep
  have h1 : 1 ≤ N := by omega
  have hp : ∀ i, i ≤ 9 → N ^ i ≤ N ^ 9 := fun i hi => Nat.pow_le_pow_right h1 hi
  have p0 := hp 0 (by norm_num)
  have p1 := hp 1 (by norm_num)
  have p2 := hp 2 (by norm_num)
  have p3 := hp 3 (by norm_num)
  have p4 := hp 4 (by norm_num)
  have p5 := hp 5 (by norm_num)
  have p6 := hp 6 (by norm_num)
  have p7 := hp 7 (by norm_num)
  have p8 := hp 8 (by norm_num)
  simp only [pow_zero, pow_one] at p0 p1
  nlinarith [p0, p1, p2, p3, p4, p5, p6, p7, p8]

/-- **Node E-T-AVOID (v1 sub-node: time of the avoidance program).** contact.md §5.9: "Engine A:
at most `s` cuts × `|darts|·|Ξ|` states × `(M_A|L|(d+2))²` Gram entries per state × an
`O(s·N_D·|L|)` dynamic program." The program of length `r` against a forbidden list `F`, with
honest callbacks. -/
theorem avoidM_time_le (H_engAM_vals : P_engAM_vals) (H_avoidRow_inv : P_avoidRow_inv) :
    P_avoidM_time_le := by
  refine ⟨20, fun U X _ _ _ I IM cI hIM F u r => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card U := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = r + I.L + Fintype.card U + F.length + cI + IM.ceU + IM.ceX + 2 :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = n * I.L + 2 * (r * I.L) + n + I.L + 3 := ⟨_, rfl⟩
  rw [← hN]
  have hval : ∀ k, (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u k).val =
      avoidRow I F u k := (H_engAM_vals I IM cI hIM).1 F u
  have hinv := fun k => H_avoidRow_inv I F u k
  -- size bounds
  have hsL : Nat.size I.L ≤ I.L := size_le_self _
  have hpow : ∀ k, k ≤ r → Nat.size (I.L ^ k) ≤ r * I.L + 1 := fun k hk =>
    (size_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hk hsL) 1)
  have hLq : sizeQ (I.L : ℚ) ≤ S := by rw [sizeQ_natCast]; omega
  -- the rows
  have hrows : ∀ k, k ≤ r → (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u k).time ≤
      k * avoidM_time_le_tStep n I.L F.length cI IM.ceU IM.ceX S := by
    intro k
    induction k with
    | zero => intro _; simp [avoidRowM]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      simp only [avoidRowM, time_bind]
      rw [hval k]
      have hk' := hpow k (by omega)
      have hk1 := hpow (k + 1) hk
      have hstep := avoidM_time_le_step I IM cI hIM F (avoidRow I F u k) (I.L ^ k) n S
        (fun hL => ⟨pow_pos hL k, fun p hp => ((hinv k).1 p hp).1⟩)
        (hn ▸ (hinv k).2.2) (by unfold gsz; rw [Nat.one_mul]; omega) hLq
        (by
          unfold gsz
          rw [← pow_succ]
          have := size_mul_le (n * I.L) (I.L ^ (k + 1))
          have := size_le_self (n * I.L)
          omega)
      rw [Nat.succ_mul]
      omega
  -- the final sum
  have hfin : (sumL (fun p : U × ℚ => (pure p.2 : TimeM ℚ)) (avoidRow I F u r)).time ≤
      n * (2 * S + 1) ^ 2 := by
    by_cases hD : 0 < I.L ^ r
    · have hlen : (avoidRow I F u r).length ≤ n := hn ▸ (hinv r).2.2
      refine (sumL_time_grid (fun p : U × ℚ => (pure p.2 : TimeM ℚ)) (avoidRow I F u r) hD
        (B := 1) (c := 0) (fun _ _ => le_rfl) (fun p hp => ((hinv r).1 p hp).1)).trans ?_
      rw [zero_add]
      refine Nat.mul_le_mul hlen (Nat.pow_le_pow_left ?_ 2)
      have hg1 : gsz (I.L ^ r) ((avoidRow I F u r).length * 1) ≤ gsz (I.L ^ r) (n * 1) :=
        gsz_mono le_rfl (Nat.mul_le_mul_right 1 hlen)
      have : gsz (I.L ^ r) (n * 1) ≤ S := by
        unfold gsz
        rw [Nat.mul_one]
        have := size_mul_le n (I.L ^ r)
        have := size_le_self n
        have := hpow r le_rfl
        omega
      omega
    · have hL0 : I.L = 0 := by
        by_contra h
        exact hD (pow_pos (Nat.pos_of_ne_zero h) r)
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := by
        rcases r with _ | r'
        · simp at hD
        · exact ⟨r', rfl⟩
      rw [hr', avoidM_time_le_row_nil I F u r' hL0]
      simp [sumL]
  -- assemble
  have htime : (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤
      r * avoidM_time_le_tStep n I.L F.length cI IM.ceU IM.ceX S + n * (2 * S + 1) ^ 2 := by
    simp only [avoidM, time_bind]
    rw [hval r]
    exact Nat.add_le_add (hrows r le_rfl) hfin
  have hN2 : 2 ≤ N := by omega
  have hrN : r ≤ N := by omega
  have hnN : n ≤ N := by omega
  have hLN : I.L ≤ N := by omega
  have hfN : F.length ≤ N := by omega
  have hcN : cI ≤ N := by omega
  have hUN : IM.ceU ≤ N := by omega
  have hXN : IM.ceX ≤ N := by omega
  have hS5 : S ≤ 5 * N ^ 2 := by
    have a1 : n * I.L ≤ N * N := Nat.mul_le_mul hnN hLN
    have a2 : r * I.L ≤ N * N := Nat.mul_le_mul hrN hLN
    have a3 : 2 * N ≤ N * N := Nat.mul_le_mul_right N hN2
    rw [sq]; omega
  have hT : avoidM_time_le_tStep n I.L F.length cI IM.ceU IM.ceX S ≤
      avoidM_time_le_tStep N N N N N N (5 * N ^ 2) := by
    unfold avoidM_time_le_tStep
    gcongr
  have h512 : 512 ≤ N ^ 9 := by
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ N ^ 9 := Nat.pow_le_pow_left hN2 9
  calc (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time
      ≤ r * avoidM_time_le_tStep n I.L F.length cI IM.ceU IM.ceX S + n * (2 * S + 1) ^ 2 := htime
    _ ≤ N * avoidM_time_le_tStep N N N N N N (5 * N ^ 2) + N * (2 * (5 * N ^ 2) + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul hrN hT)
          (Nat.mul_le_mul hnN (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ 512 * N ^ 9 := avoidM_time_le_poly N hN2
    _ ≤ N ^ 9 * N ^ 9 := Nat.mul_le_mul_right _ h512
    _ = N ^ 18 := by ring
    _ ≤ N ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- The frozen statement of `CritFPTAS.EngA.avoidM_time_le` (`EngANodes.lean:199`), verbatim, from
the two assumed frozen nodes `engAM_vals` and `avoidRow_inv` (its `may_assume` list). -/
theorem avoidM_time_le_proof (H_engAM_vals : P_engAM_vals) (H_avoidRow_inv : P_avoidRow_inv) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (cI : ℕ), IM.Honest cI → ∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤
        (r + I.L + Fintype.card U + F.length + cI + IM.ceU + IM.ceX + 2) ^ C :=
  avoidM_time_le H_engAM_vals H_avoidRow_inv

end CritFPTAS.EngA.N
