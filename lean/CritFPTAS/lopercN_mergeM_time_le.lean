import CritFPTAS.LOPercLemmas

/-!
# loperc node M2a `mergeM_time_le` (time of the merge mirror)

Frozen statement: `LOPercNodes.lean:562` (`CritFPTAS.LOPerc.mergeM_time_le`, v1 sub-node of M2);
design report `formalization/reports/LOPERC-design.md` §12.2, §13.  `may_assume`: none.

Source: LOPercNodes M2a docstring, "**Time of the merge mirror** (COMPUTABLE-SIMPLIFIED §3 Step 4:
"`lmoPercM_time_le`"), times the declared key price `ce + 1` (`dedupL ce`, `eqC ce`)".

## Proof

Write `n = size o` and `X = n + 2 ≥ 2`.  From the definition of `ObjRepT.size`: the width `o.r`,
the number of entries `o.ent.length`, and the bit size `sizeQ (e.2 p q)` of every core entry of
every entry `e ∈ o.ent` are `≤ n` (`mgt_r_le`, `mgt_len_le`, `mgt_entry_le`).  `mergeM ce o`
runs four stages:

1. the key list `mapL (pure ∘ Prod.fst) o.ent`: time `length + 1 ≤ X` (`mapL_time`);
2. `dedupL ce` of the keys: time `≤ (length + 1)² (ce + 2) ≤ (ce + 1) X³` (`dedupL_time_le`);
3. for each of the `≤ n` distinct keys `κ` (`List.dedup_sublist`): `filterL (eqC ce · κ) o.ent`,
   time `≤ length (ce + 1) + 1` (`filterL_time_le`, `eqC_time`), then `sumCoresM` of the filtered
   sublist (`List.filter_sublist`): an `r × r` table (`tabM_time_le`, twice) of sums `sumL` of
   `≤ n` reads `readM` (cost `p + q + 2 ≤ 2n + 2`) of rationals of size `≤ n`.  All suffix sums are
   bounded by clearing denominators (`sumL_time_sz` with `Nb = S = n`, the grid of the product of
   the denominators, `sumSz n n = 2n² + n + size n + 4`), so one sum costs `≤ X¹²`, the table
   `≤ X¹⁶`, and one key `≤ (ce + 1) X¹⁷`;
4. `pure`: time `0`.

Summing (`mapL_time_le_mem` for stage 3): `time ≤ (ce + 1) X²⁰`; the witness is `C = 20`.

## Reuse

`CriticalCounting.Ising.Cost.TimeM.{time_bind, time_pure}`,
`CriticalCounting.Ising.Cost.{mapL_time, mapL_val, filterL_val, size_le_self}` (`Ising/Cost/TimeM.lean`), `CriticalCounting.Walks.Cost.{dedupL_time_le, dedupL_val, eqC_time,
filterL_time_le, mapL_time_le_mem}` (`Walks/Cost/HCBase.lean`), `CriticalCounting.Walks.Cost.
{sumL_time_sz, sumSz}` (`Walks/Cost/HCLevelBase.lean`: sums by clearing denominators),
`CriticalCounting.Walks.Solve.{tabM_time_le, readM_val}` (`Walks/SolveCost.lean`); Mathlib `List.le_sum_of_mem`, `Finset.single_le_sum`,
`List.dedup_sublist`, `List.filter_sublist`, `List.Sublist.length_le`, `List.Sublist.subset`,
`Nat.pow_le_pow_right`.  Helpers carry the prefix `mgt_` (merge time) to avoid clashes with the
parallel node files in `CritFPTAS.LOPerc.N`.
-/

namespace CritFPTAS.LOPerc.N

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM tabM readM_val tabM_time_le)
open CriticalCounting.Walks.Cost (eqC eqC_time dedupL dedupL_val dedupL_time_le filterL_time_le
  mapL_time_le_mem sumL_time_sz sumSz)

section MergeTime

variable {d : ℕ}

/-! ### Power bookkeeping with `X ≥ 2` -/

theorem mgt_pow_le {X : ℕ} (hX : 2 ≤ X) {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Two terms below `X^k` sum below `X^(k+1)`. -/
theorem mgt_add_le {X : ℕ} (hX : 2 ≤ X) {a b k : ℕ} (ha : a ≤ X ^ k) (hb : b ≤ X ^ k) :
    a + b ≤ X ^ (k + 1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (X ^ k) hX
  omega

/-- A factor `≤ X` raises the power by one. -/
theorem mgt_mul_le {X : ℕ} {a b k : ℕ} (ha : a ≤ X) (hb : b ≤ X ^ k) : a * b ≤ X ^ (k + 1) := by
  rw [pow_succ, Nat.mul_comm (X ^ k) X]
  exact Nat.mul_le_mul ha hb

/-! ### Size bounds read off `ObjRepT.size` -/

theorem mgt_r_le {V : Type} [DecidableEq V] (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

theorem mgt_len_le {V : Type} [DecidableEq V] (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

theorem mgt_entry_le {V : Type} [DecidableEq V] (o : ObjRepT V d)
    {e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ} (he : e ∈ o.ent) (p q : Fin o.r) :
    sizeQ (e.2 p q) ≤ o.size := by
  have h1 : sizeQ (e.2 p q) ≤ ∑ i, ∑ j, sizeQ (e.2 i j) :=
    calc sizeQ (e.2 p q) ≤ ∑ j, sizeQ (e.2 p j) :=
          Finset.single_le_sum (f := fun j => sizeQ (e.2 p j)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ q)
      _ ≤ ∑ i, ∑ j, sizeQ (e.2 i j) :=
          Finset.single_le_sum (f := fun i => ∑ j, sizeQ (e.2 i j)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ p)
  have h2 : e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j) ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  unfold ObjRepT.size; omega

/-! ### Time of one core sum and of `sumCoresM` -/

/-- **Time of `sumCoresM`** on a list of `≤ N` entries of width `r ≤ N` whose core entries have
size `≤ N`: `≤ (N + 2)^16`. -/
theorem mgt_sumCoresM_time_le {V : Type} {r N : ℕ} (l : List (TKey V d × Matrix (Fin r) (Fin r) ℚ))
    (hr : r ≤ N) (hl : l.length ≤ N) (hs : ∀ e ∈ l, ∀ p q, sizeQ (e.2 p q) ≤ N) :
    (sumCoresM l).time ≤ (N + 2) ^ 16 := by
  have hX : 2 ≤ N + 2 := by omega
  have hsum : ∀ p q : Fin r, (sumL (fun e => readM e.2 p q) l).time ≤ (N + 2) ^ 12 := by
    intro p q
    have h := sumL_time_sz (fun e => readM e.2 p q) l (S := N) (c := 2 * N + 2) (Nb := N) hl
      (fun e _ => by
        show p.val + q.val + 2 ≤ 2 * N + 2
        have := p.isLt; have := q.isLt; omega)
      (fun e he => by simpa [readM_val] using hs e he p q)
    refine h.trans ?_
    -- `N (2N + 2 + (2 sumSz N N + 1)²) ≤ X^12`
    have hsz : Nat.size N ≤ N := size_le_self N
    have h1 : 2 * sumSz N N + 1 ≤ (N + 2) ^ 5 := by
      unfold sumSz
      have h3 : (N + 2) ^ 5 = (N + 2) ^ 2 * (N + 2) ^ 3 := by ring
      have h4 : 8 ≤ (N + 2) ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ (N + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      have h5 : (N + 2) ^ 2 * 8 ≤ (N + 2) ^ 2 * (N + 2) ^ 3 := Nat.mul_le_mul_left _ h4
      nlinarith
    have h2 : (2 * sumSz N N + 1) ^ 2 ≤ (N + 2) ^ 10 := by
      calc (2 * sumSz N N + 1) ^ 2 ≤ ((N + 2) ^ 5) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (N + 2) ^ 10 := by ring
    have h3 : 2 * N + 2 ≤ (N + 2) ^ 10 := by
      calc 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
        _ ≤ (N + 2) ^ 10 := mgt_pow_le hX (by norm_num)
    have h4 : 2 * N + 2 + (2 * sumSz N N + 1) ^ 2 ≤ (N + 2) ^ 11 := mgt_add_le hX h3 h2
    exact mgt_mul_le (by omega) h4
  unfold sumCoresM
  refine (tabM_time_le _ _ _ ((N + 2) ^ 14) (fun p => ?_)).trans ?_
  · refine (tabM_time_le _ _ _ ((N + 2) ^ 12) (fun q => hsum p q)).trans ?_
    have e1 : r * (N + 2) ^ 12 ≤ (N + 2) ^ 13 := mgt_mul_le (by omega) le_rfl
    have e2 : r + 1 ≤ (N + 2) ^ 13 :=
      (show r + 1 ≤ (N + 2) ^ 1 by rw [pow_one]; omega).trans (mgt_pow_le hX (by norm_num))
    have := mgt_add_le hX e1 e2
    omega
  · have e1 : r * (N + 2) ^ 14 ≤ (N + 2) ^ 15 := mgt_mul_le (by omega) le_rfl
    have e2 : r + 1 ≤ (N + 2) ^ 15 :=
      (show r + 1 ≤ (N + 2) ^ 1 by rw [pow_one]; omega).trans (mgt_pow_le hX (by norm_num))
    have := mgt_add_le hX e1 e2
    omega

/-! ### The merge mirror -/

/-- **[PROVED] (v1, sub-node of M2) M2a. Time of the merge mirror** (COMPUTABLE-SIMPLIFIED §3 Step 4:
"`lmoPercM_time_le`"), times the declared key price `ce + 1` (`dedupL ce`, `eqC ce`).  Plan:
`dedupL_time_le`, `filterL_time`, `mapL_time`, `sumL_time_le` with the partial sums of the cores
on one grid (clearing denominators). -/
theorem mergeM_time_le_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (ce : ℕ),
      (mergeM ce o).time ≤ (ce + 1) * (o.size + 2) ^ C := by
  refine ⟨20, fun V _ o ce => ?_⟩
  have hX : 2 ≤ o.size + 2 := by omega
  have hr := mgt_r_le o
  have hl := mgt_len_le o
  -- stage 3: one key
  have hbody : ∀ κ : TKey V d,
      (do
        let fl ← filterL (fun e => eqC ce e.1 κ) o.ent
        let S ← sumCoresM fl
        pure (κ, S) : TimeM (TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).time ≤
        (ce + 1) * (o.size + 2) ^ 17 := by
    intro κ
    simp only [time_bind, time_pure, add_zero]
    have hf := filterL_time_le (fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ => eqC ce e.1 κ)
      (c := ce) (fun _ => le_rfl) o.ent
    have hsub := List.filter_sublist (p := fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ =>
      (eqC ce e.1 κ).val) (l := o.ent)
    have hs := mgt_sumCoresM_time_le
      ((filterL (fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ => eqC ce e.1 κ) o.ent).val)
      hr (by rw [filterL_val]; exact hsub.length_le.trans hl)
      (fun e he p q => by
        rw [filterL_val] at he
        exact mgt_entry_le o (hsub.subset he) p q)
    have e1 : o.ent.length * (ce + 1) + 1 ≤ (ce + 1) * (o.size + 2) ^ 16 := by
      have : o.ent.length * (ce + 1) + 1 ≤ (ce + 1) * (o.size + 2) := by nlinarith
      exact this.trans (Nat.mul_le_mul_left _ (by
        simpa using mgt_pow_le hX (show 1 ≤ 16 by norm_num)))
    have e2 : (o.size + 2) ^ 16 ≤ (ce + 1) * (o.size + 2) ^ 16 :=
      Nat.le_mul_of_pos_left _ (by omega)
    have e3 : (ce + 1) * (o.size + 2) ^ 16 + (ce + 1) * (o.size + 2) ^ 16 ≤
        (ce + 1) * (o.size + 2) ^ 17 := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (mgt_add_le hX le_rfl le_rfl)
    omega
  simp only [mergeM, time_bind, time_pure, add_zero, mapL_val]
  -- stage 1
  have h1 : (mapL (fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ =>
      (pure e.1 : TimeM (TKey V d))) o.ent).time = o.ent.length + 1 := by
    rw [mapL_time]; simp
  -- stage 2
  have h2 := dedupL_time_le ce (o.ent.map fun e => (pure e.1 : TimeM (TKey V d)).val)
  rw [List.length_map] at h2
  -- stage 3
  have hlen : (dedupL ce (o.ent.map fun e => (pure e.1 : TimeM (TKey V d)).val)).val.length ≤
      o.size := by
    rw [dedupL_val]
    exact (List.dedup_sublist _).length_le.trans (by rw [List.length_map]; exact hl)
  have h3 := mapL_time_le_mem (fun κ : TKey V d => (do
        let fl ← filterL (fun e => eqC ce e.1 κ) o.ent
        let S ← sumCoresM fl
        pure (κ, S) : TimeM (TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)))
    (dedupL ce (o.ent.map fun e => (pure e.1 : TimeM (TKey V d)).val)).val
    (c := (ce + 1) * (o.size + 2) ^ 17) (fun κ _ => hbody κ)
  rw [h1]
  -- bookkeeping: stages 1 + 2 below `(ce + 1) X^19`, stage 3 below `(ce + 1) X^19`
  have hlX : o.ent.length + 1 ≤ o.size + 2 := by omega
  have hA : 1 ≤ ce + 1 := by omega
  have p2 : 2 * (o.size + 2) ^ 2 ≤ (o.size + 2) ^ 3 := by
    have : (o.size + 2) ^ 2 + (o.size + 2) ^ 2 ≤ (o.size + 2) ^ 3 :=
      mgt_add_le hX (a := (o.size + 2) ^ 2) (b := (o.size + 2) ^ 2) le_rfl le_rfl
    omega
  have q2 : (o.ent.length + 1) ^ 2 * (ce + 2) ≤ (ce + 1) * (o.size + 2) ^ 3 := by
    have a1 : (o.ent.length + 1) ^ 2 ≤ (o.size + 2) ^ 2 := Nat.pow_le_pow_left hlX 2
    have a2 : (o.ent.length + 1) ^ 2 * (ce + 2) ≤ (o.size + 2) ^ 2 * (2 * (ce + 1)) :=
      Nat.mul_le_mul a1 (by omega)
    have a3 : (o.size + 2) ^ 2 * (2 * (ce + 1)) = (ce + 1) * (2 * (o.size + 2) ^ 2) := by ring
    have a4 : (ce + 1) * (2 * (o.size + 2) ^ 2) ≤ (ce + 1) * (o.size + 2) ^ 3 :=
      Nat.mul_le_mul_left _ p2
    omega
  have q1 : o.ent.length + 1 ≤ (ce + 1) * (o.size + 2) ^ 3 := by
    have a1 : o.size + 2 ≤ (o.size + 2) ^ 3 := by
      simpa using mgt_pow_le hX (show 1 ≤ 3 by norm_num)
    have a2 : (o.size + 2) ^ 3 ≤ (ce + 1) * (o.size + 2) ^ 3 := Nat.le_mul_of_pos_left _ hA
    omega
  have q12 : o.ent.length + 1 + (o.ent.length + 1) ^ 2 * (ce + 2) ≤ (ce + 1) * (o.size + 2) ^ 19 := by
    have a1 : (ce + 1) * (o.size + 2) ^ 3 + (ce + 1) * (o.size + 2) ^ 3 ≤
        (ce + 1) * (o.size + 2) ^ 4 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (mgt_add_le hX le_rfl le_rfl)
    have a2 : (ce + 1) * (o.size + 2) ^ 4 ≤ (ce + 1) * (o.size + 2) ^ 19 :=
      Nat.mul_le_mul_left _ (mgt_pow_le hX (by norm_num))
    omega
  have q3 : (dedupL ce (o.ent.map fun e => (pure e.1 : TimeM (TKey V d)).val)).val.length *
      ((ce + 1) * (o.size + 2) ^ 17 + 1) + 1 ≤ (ce + 1) * (o.size + 2) ^ 19 := by
    set k := (dedupL ce (o.ent.map fun e => (pure e.1 : TimeM (TKey V d)).val)).val.length
    have a0 : k ≤ o.size + 2 := by omega
    have a1 : k * ((ce + 1) * (o.size + 2) ^ 17) ≤ (ce + 1) * (o.size + 2) ^ 18 := by
      have : k * ((ce + 1) * (o.size + 2) ^ 17) = (ce + 1) * (k * (o.size + 2) ^ 17) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (mgt_mul_le a0 le_rfl)
    have a2 : k + 1 ≤ (ce + 1) * (o.size + 2) ^ 18 := by
      have b1 : o.size + 2 ≤ (o.size + 2) ^ 18 := by
        simpa using mgt_pow_le hX (show 1 ≤ 18 by norm_num)
      have b2 : (o.size + 2) ^ 18 ≤ (ce + 1) * (o.size + 2) ^ 18 := Nat.le_mul_of_pos_left _ hA
      omega
    have a3 : (ce + 1) * (o.size + 2) ^ 18 + (ce + 1) * (o.size + 2) ^ 18 ≤
        (ce + 1) * (o.size + 2) ^ 19 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (mgt_add_le hX le_rfl le_rfl)
    have a4 : k * ((ce + 1) * (o.size + 2) ^ 17 + 1) + 1 =
        k * ((ce + 1) * (o.size + 2) ^ 17) + (k + 1) := by ring
    omega
  have fin : (ce + 1) * (o.size + 2) ^ 19 + (ce + 1) * (o.size + 2) ^ 19 ≤
      (ce + 1) * (o.size + 2) ^ 20 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (mgt_add_le hX le_rfl le_rfl)
  omega

/-- Alias under the frozen name (for the assembly: pass `@CritFPTAS.LOPerc.N.mergeM_time_le d` for
`H_mergeM_time_le` of M2 `lmoPercM_time_le_proof`). -/
theorem mergeM_time_le :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (ce : ℕ),
      (mergeM ce o).time ≤ (ce + 1) * (o.size + 2) ^ C :=
  mergeM_time_le_proof

end MergeTime

end CritFPTAS.LOPerc.N
