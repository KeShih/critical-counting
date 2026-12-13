import CriticalCounting.Ising.Cost.TimeM
import CriticalCounting.Ising.SpineRunBits

/-!
# Cost of the outer deletion product `runQ`

Paper (§1.2/§1.4, end): "Finally telescope physical vertex removal on `G̃` … additive error
`O_Δ(ε/n)` per ratio suffices for the relative product." The formalized outer loop is
`Spine.Plan.runQ f K U l` (`Ising/SpineOuter.lean`): for each port `x` of the list `l`,
multiply by `1 + Σ_{k<K} f U x (k+1)` and erase `x` from `U`.

This module gives the monadic mirror `runQM` (value theorem `runQM_val`), with the
coefficient oracle passed as a *monadic parameter* `f : Finset V → V → ℕ → TimeM ℚ`, and the
time bound `runQM_time_le`:

  time ≤ |l| · ((K+2)(2(|l|+1)T + 1)² + |U|·eqc + 1) + 1 + Σ_{(W,x) ∈ queries U l} Σ_{k<K} time(f W x (k+1)),

where `T = 2K·size A + K + size Bn + 4` and every live oracle value has a clearing-denominator
witness `RunCost.Price (f W x (k+1)).val A Bn` (the existing size notion of
`Ising/SpineRunBits.lean`). The number of oracle calls is exactly `K·|l|`
(`length_queries`).

Cost conventions are those of `Ising/Cost/TimeM.lean`; `Finset.erase` is charged
`|U|·eqc + 1` (a scan comparing with every element, `eqc` the cost of one equality test).

Deviations.
* `Finset.sum` over `range K` is evaluated as the `foldr` sum over `List.range K` (the order in
  which `Finset.sum` is defined); the value theorem identifies the two.
* Intermediate sizes are bounded through `Price` (clearing denominators), not through the crude
  `sizeQ_add_le`, which would give an exponential bound for iterated sums.
-/

namespace CriticalCounting.Ising.Cost
open TimeM Finset
open CriticalCounting.Ising.Spine.Plan

/-! ## Sizes from clearing-denominator witnesses -/

section Price
open RunCost

theorem price_mono {x : ℚ} {A A' : ℕ} {B : ℝ} (h : Price x A B) (hA : A ≤ A') : Price x A' B := by
  obtain ⟨D, hD, hDA, hc, hx⟩ := h
  exact ⟨D, hD, hDA.trans hA, hc, hx⟩

theorem price_bound {x : ℚ} {A : ℕ} {B B' : ℝ} (h : Price x A B) (hB : B ≤ B') : Price x A B' := by
  obtain ⟨D, hD, hDA, hc, hx⟩ := h
  exact ⟨D, hD, hDA, hc, hx.trans hB⟩

/-- A clearing witness bounds the bit size. -/
theorem sizeQ_le_of_price {x : ℚ} {A Bn : ℕ} (h : Price x A (Bn : ℝ)) :
    sizeQ x ≤ Nat.size (Bn * A) + Nat.size A := by
  obtain ⟨hd, hn⟩ := fields h
  have hn' : x.num.natAbs ≤ Bn * A := by exact_mod_cast hn
  exact Nat.add_le_add (size_mono hn') (size_mono hd)

/-- A sum of `m` values, each with witness `(A, Bn)`, has witness `(A^m, m·Bn)`. -/
theorem price_list_sum (l : List ℚ) {A Bn : ℕ} (h : ∀ x ∈ l, Price x A (Bn : ℝ)) :
    Price l.sum (A ^ l.length) ((l.length * Bn : ℕ) : ℝ) := by
  induction l with
  | nil => simpa using RunCost.zero
  | cons a l ih =>
    have h1 := RunCost.add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
    rw [List.sum_cons, List.length_cons, pow_succ']
    refine price_bound h1 (le_of_eq ?_)
    push_cast; ring

theorem price_pow (x : ℚ) {A Bn : ℕ} (h : Price x A (Bn : ℝ)) (m : ℕ) :
    Price (x ^ m) (A ^ m) ((Bn ^ m : ℕ) : ℝ) := by
  induction m with
  | zero => simpa using RunCost.one
  | succ m ih =>
    have h1 := RunCost.mul ih h
    rw [pow_succ, pow_succ]
    push_cast at h1 ⊢
    exact h1

/-- The size bound used for an `m`-term sum with `m ≤ K`. -/
theorem size_sum_le {A Bn m K : ℕ} (hm : m ≤ K) :
    Nat.size (A ^ m) + Nat.size (m * Bn * A ^ m) ≤ 2 * K * Nat.size A + K + Nat.size Bn + 2 := by
  have h1 := size_pow_le A m
  have h2 := size_mul_le (m * Bn) (A ^ m)
  have h3 := size_mul_le m Bn
  have h4 := size_le_self m
  have h5 : m * Nat.size A ≤ K * Nat.size A := Nat.mul_le_mul_right _ hm
  have h6 : 2 * K * Nat.size A = K * Nat.size A + K * Nat.size A := by ring
  omega

end Price

/-! ## The monadic outer product -/

section RunQ
variable {V : Type} [DecidableEq V]

/-- `Finset.erase`: one equality test (cost `eqc`) per element, plus one step. -/
def eraseM (eqc : ℕ) (U : Finset V) (x : V) : TimeM (Finset V) :=
  charge (U.erase x) (U.card * eqc + 1)

/-- Monadic mirror of `Spine.Plan.runQ`. -/
def runQM (f : Finset V → V → ℕ → TimeM ℚ) (K eqc : ℕ) : Finset V → List V → TimeM ℚ
  | _, [] => charge 1 1
  | U, x :: xs => do
    let s ← sumL (fun k => f U x (k+1)) (List.range K)
    let a ← addQ 1 s
    let W ← eraseM eqc U x
    let rest ← runQM f K eqc W xs
    mulQ a rest

theorem sum_range_list (g : ℕ → ℚ) (K : ℕ) :
    ∑ k ∈ range K, g k = ((List.range K).map g).sum := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem runQM_val (f : Finset V → V → ℕ → TimeM ℚ) (K eqc : ℕ) (U : Finset V) (l : List V) :
    (runQM f K eqc U l).val = runQ (fun W x k => (f W x k).val) K U l := by
  induction l generalizing U with
  | nil => rfl
  | cons x xs ih =>
    simp only [runQM, val_bind, sumL_val, addQ, mulQ, eraseM, val_charge, ih, runQ,
      sum_range_list]

theorem length_queries (U : Finset V) (l : List V) : (queries U l).length = l.length := by
  induction l generalizing U with
  | nil => rfl
  | cons x xs ih => simp [queries, ih]

/-- Total oracle time over the actual query list. -/
def oracleTime (f : Finset V → V → ℕ → TimeM ℚ) (K : ℕ) (U : Finset V) (l : List V) : ℕ :=
  ((queries U l).map (fun a => ((List.range K).map (fun k => (f a.1 a.2 (k+1)).time)).sum)).sum

/-- Size budget per operand. -/
def opSize (K sA sB : ℕ) : ℕ := 2 * K * sA + K + sB + 4

/-- Cost of one outer step: `K` sums, one `1 + ·`, one product, one erase. -/
def stepBound (K eqc L C sA sB : ℕ) : ℕ :=
  (K + 2) * (2 * ((L + 1) * opSize K sA sB) + 1) ^ 2 + C * eqc + 1

/-- The arithmetic and bookkeeping part of the bound for `n` outer steps. -/
def runBound (K eqc n L C sA sB : ℕ) : ℕ := n * stepBound K eqc L C sA sB + 1

variable (f : Finset V → V → ℕ → TimeM ℚ) (K eqc : ℕ) {A Bn : ℕ}

omit [DecidableEq V] in
/-- Size of every operand of one step. -/
private theorem step_sizes (hcap : ∀ W x, x ∈ W → ∀ k < K, RunCost.Price (f W x (k+1)).val A (Bn:ℝ))
    (U : Finset V) (x : V) (hx : x ∈ U) :
    (∀ k ∈ List.range K, sizeQ (f U x (k+1)).val ≤ opSize K (Nat.size A) (Nat.size Bn)) ∧
    (∀ j, sizeQ (((List.range K).drop j).map (fun k => (f U x (k+1)).val)).sum ≤
      opSize K (Nat.size A) (Nat.size Bn)) ∧
    RunCost.Price (1 + ((List.range K).map (fun k => (f U x (k+1)).val)).sum) (A ^ K)
      (((1 + K * Bn) : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ List.range K, RunCost.Price (f U x (k+1)).val A (Bn:ℝ) :=
    fun k hk => hcap U x hx k (List.mem_range.mp hk)
  refine ⟨fun k hk => ?_, fun j => ?_, ?_⟩
  · have h := sizeQ_le_of_price (hterm k hk)
    have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (fun h0 => by simp [h0] at hk)
    have h2 := size_mul_le Bn A
    have h3 : Nat.size A ≤ K * Nat.size A := Nat.le_mul_of_pos_left _ hK
    unfold opSize; nlinarith
  · have hall : ∀ y ∈ ((List.range K).drop j).map (fun k => (f U x (k+1)).val),
        RunCost.Price y A (Bn:ℝ) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      exact hterm k (List.mem_of_mem_drop hk)
    have h := sizeQ_le_of_price (price_list_sum _ hall)
    have hm : (((List.range K).drop j).map (fun k => (f U x (k+1)).val)).length ≤ K := by simp
    have := size_sum_le (A := A) (Bn := Bn) hm
    unfold opSize; omega
  · have hall : ∀ y ∈ (List.range K).map (fun k => (f U x (k+1)).val),
        RunCost.Price y A (Bn:ℝ) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      exact hterm k hk
    have h := RunCost.add RunCost.one (price_list_sum _ hall)
    rw [one_mul] at h
    simp only [List.length_map, List.length_range] at h
    refine price_bound h (le_of_eq ?_)
    push_cast; ring

theorem runQM_time_le (hcap : ∀ W x, x ∈ W → ∀ k < K, RunCost.Price (f W x (k+1)).val A (Bn:ℝ))
    (U : Finset V) (l : List V) (hnd : l.Nodup) (hh : ∀ x ∈ l, x ∈ U)
    (L C : ℕ) (hL : l.length ≤ L) (hC : U.card ≤ C) :
    (runQM f K eqc U l).time ≤
      runBound K eqc l.length L C (Nat.size A) (Nat.size Bn) + oracleTime f K U l ∧
    RunCost.Price (runQM f K eqc U l).val ((A ^ K) ^ l.length) (((1 + K * Bn) ^ l.length : ℕ) : ℝ) := by
  set T := opSize K (Nat.size A) (Nat.size Bn) with hT
  induction l generalizing U with
  | nil =>
    refine ⟨by simp [runQM, runBound, oracleTime, queries], ?_⟩
    simpa [runQM] using RunCost.one
  | cons x xs ih =>
    have hx : x ∈ U := hh x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ U.erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (h ▸ hy), hh y (List.mem_cons_of_mem x hy)⟩
    have hC' : (U.erase x).card ≤ C := (card_erase_le).trans hC
    have hL' : xs.length + 1 ≤ L := by simpa using hL
    obtain ⟨ihT, ihP⟩ := ih (U.erase x) (List.nodup_cons.mp hnd).2 hxs (by omega) hC'
    obtain ⟨hs1, hs2, hp1⟩ := step_sizes f K hcap U x hx
    set g := fun k => f U x (k+1)
    set s := sumL g (List.range K)
    set rest := runQM f K eqc (U.erase x) xs
    have hsv : s.val = ((List.range K).map (fun k => (f U x (k+1)).val)).sum := by
      simp [s, g]
    -- sizes of the operands
    have hS1 : sizeQ s.val ≤ T := by rw [hsv]; simpa using hs2 0
    have hS2 : sizeQ (1 + s.val) ≤ T := by
      rw [hsv]
      have h := sizeQ_le_of_price hp1
      have h2 := size_mul_le (1 + K * Bn) (A ^ K)
      have h3 := size_add_le 1 (K * Bn)
      have h4 := size_mul_le K Bn
      have h5 := size_le_self K
      have h6 := size_pow_le A K
      rw [size_one] at h3
      have h7 : 2 * K * Nat.size A = K * Nat.size A + K * Nat.size A := by ring
      simp only [hT, opSize]; omega
    have hS3 : sizeQ rest.val ≤ xs.length * T + 3 := by
      have h := sizeQ_le_of_price ihP
      have h1 := size_pow_le (A ^ K) xs.length
      have h2 := size_mul_le ((1 + K * Bn) ^ xs.length) ((A ^ K) ^ xs.length)
      have h3 := size_pow_le (1 + K * Bn) xs.length
      have h4 := size_pow_le A K
      have h5 := size_add_le 1 (K * Bn)
      have h6 := size_mul_le K Bn
      have h7 := size_le_self K
      rw [size_one] at h5
      have e1 : xs.length * Nat.size (A ^ K) ≤ xs.length * (K * Nat.size A + 1) :=
        Nat.mul_le_mul_left _ h4
      have e2 : xs.length * Nat.size (1 + K * Bn) ≤ xs.length * (K + Nat.size Bn + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have e3 : xs.length * T = xs.length * (K * Nat.size A + 1) + xs.length * (K + Nat.size Bn + 2)
          + xs.length * (K * Nat.size A + 1) := by simp only [hT, opSize]; ring
      omega
    have hT3 : 3 ≤ T := by simp only [hT, opSize]; omega
    set S := (L + 1) * T with hS
    have hTL : xs.length * T + 3 ≤ S := by
      have : (xs.length + 1) * T ≤ L * T := Nat.mul_le_mul_right _ hL'
      simp only [hS]; nlinarith
    have hTS : T ≤ S := by simp only [hS]; nlinarith
    have hsum : s.time ≤ ((List.range K).map (fun k => (g k).time)).sum + K * (2 * S + 1) ^ 2 := by
      have h := sumL_time_le g (List.range K) S (fun k hk => (hs1 k hk).trans hTS)
        (fun j => by have := hs2 j; simp only [g]; omega)
      simpa using h
    have hadd : (sizeQ 1 + sizeQ s.val + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by rw [sizeQ_one]; omega) 2
    have hmul : (sizeQ (1 + s.val) + sizeQ rest.val + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    refine ⟨?_, ?_⟩
    · have ht : (runQM f K eqc U (x :: xs)).time = s.time + (sizeQ 1 + sizeQ s.val + 1) ^ 2 +
          (U.card * eqc + 1) + rest.time + (sizeQ (1 + s.val) + sizeQ rest.val + 1) ^ 2 := by
        simp only [runQM, time_bind, addQ, mulQ, eraseM, time_charge, val_charge, s, rest, g]
        omega
      have hor : oracleTime f K U (x :: xs) = ((List.range K).map (fun k => (g k).time)).sum +
          oracleTime f K (U.erase x) xs := by
        simp [oracleTime, queries, g]
      have hrun : runBound K eqc (x :: xs).length L C (Nat.size A) (Nat.size Bn) =
          runBound K eqc xs.length L C (Nat.size A) (Nat.size Bn) +
          ((K + 2) * (2 * S + 1) ^ 2 + C * eqc + 1) := by
        simp only [runBound, stepBound, List.length_cons, hS, ← hT]
        ring
      have hUC : U.card * eqc ≤ C * eqc := Nat.mul_le_mul_right _ hC
      rw [ht, hor, hrun]
      have hK2 : K * (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 =
          (K + 2) * (2 * S + 1) ^ 2 := by ring
      omega
    · have hm := RunCost.mul hp1 ihP
      have hv : (runQM f K eqc U (x :: xs)).val = (1 + s.val) * rest.val := by
        simp [runQM, addQ, mulQ, eraseM, s, rest, g]
      rw [hv, hsv]
      refine price_bound (price_mono hm (le_of_eq (by rw [List.length_cons]; ring))) (le_of_eq ?_)
      simp only [List.length_cons]; push_cast; ring

end RunQ

end CriticalCounting.Ising.Cost
