import CriticalCounting.Walks.Cost.IsingBase
import CriticalCounting.Walks.Ising.FinalDefs

/-!
# Walks/Cost/IsingParams: the parameters `M`, `J` and the dart list, in `TimeM`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.2:

> Put `m = |E(G)|`. For each insertion take
>   `ξ = (ε / (16 d² N A (m+1)))^{d+1},   M ≥ 4 d² D / ξ,   (1 − 1/d)^{2J} ≤ ξ/4`.
> … The least such `M` is polynomial and the least `J` logarithmic in `(n+2)/ε`.

The algorithm `Final.isingAlg` uses the closed forms `Mpar`, `Jpar` of `FinalDefs.lean`
(`kPar = ⌈errDen/ε⌉`, `Mpar = 4 d² D kPar^Δ`, `Jpar = d (1 + Δ (⌊log₂ kPar⌋ + 1))`) and the dart
list `dartList n m Δ`.  This file computes them in the cost model `Ising/Cost/TimeM.lean`:

* `divN a b`: natural division, charged `(size a + size b + 1)²` (the price stated for `/` in the
  docstring of `TimeM.lean`; the file defines no `divN`, so it is defined here with that price);
* `log2M n`: `⌊log₂ n⌋` by repeated halving (`log2M_val`, `log2M_time`);
* `powN a k`: `a^k` by `k` multiplications (`powN_val`, `powN_time`);
* **`paramsM n m Δ ε`**: `(Mpar n m Δ ε, Jpar n m Δ ε)` (`paramsM_val`), with the time bound
  `paramsM_time` in terms of the bit sizes of `errDen`, `ε` and `kPar`;
* `finRangeM k`: the list `[0, …, k−1]` of `Fin k`, charged `(k + 1)(size k + 2)` (one counter
  increment per entry); `dartListM n m Δ` builds `dartList n m Δ` from three such ranges by
  charged maps and concatenations (`dartListM_val`, `dartListM_time`);
* `nodup_dartList`: the dart list has no repetitions (needed by the Gram value theorems).
* Times: `paramsM_time` (in terms of the sizes of `parBig` — the sum of all natural operands —,
  `errDen`, `ε`, `kPar`; `log2M_time`, `powN_time`), `dartListM_time ≤ 30 (n + m + Δ + 2)²`.

## Deviations

* `finRangeM` is a declared primitive (enumeration of `0, …, k−1`), with the price of `k`
  counter increments of size `≤ size k + 1`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Ising CriticalCounting.Ising.Proposal

/-! ## Natural division, logarithm, power -/

/-- Natural division, charged `(size a + size b + 1)²`. -/
def divN (a b : ℕ) : TimeM ℕ := charge (a / b) ((sizeN a + sizeN b + 1) ^ 2)

/-- `⌊log₂ n⌋` by halving, with fuel. -/
def log2Aux : ℕ → ℕ → TimeM ℕ
  | 0, _ => pure 0
  | f + 1, n => do
    let b ← ltN n 2
    if b then pure 0 else do
      let q ← divN n 2
      let r ← log2Aux f q
      addN r 1

/-- `⌊log₂ n⌋` (`Nat.log 2 n`). -/
def log2M (n : ℕ) : TimeM ℕ := log2Aux n n

theorem log2Aux_val : ∀ f n, n ≤ f → (log2Aux f n).val = Nat.log 2 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by omega
            subst this; rfl
  | succ f ih =>
    intro n hn
    by_cases h2 : n < 2
    · simp [log2Aux, ltN, h2, Nat.log_of_lt h2]
    · have h2' : ¬ n < 2 := h2
      simp only [log2Aux, val_bind, ltN_val, h2', decide_false, Bool.false_eq_true, if_false,
        divN, val_charge, addN]
      rw [ih (n / 2) (by omega), Nat.log_of_one_lt_of_le (b := 2) (n := n) (by norm_num) (by omega)]

theorem log2M_val (n : ℕ) : (log2M n).val = Nat.log 2 n := log2Aux_val n n le_rfl

theorem size_two : Nat.size 2 = 2 := by decide

theorem log2Aux_le : ∀ f n, (log2Aux f n).val ≤ f := by
  intro f
  induction f with
  | zero => intro n; simp [log2Aux]
  | succ f ih =>
    intro n
    by_cases h2 : n < 2
    · simp [log2Aux, ltN, h2]
    · have h2' : ¬ n < 2 := h2
      simp only [log2Aux, val_bind, ltN_val, h2', decide_false, Bool.false_eq_true, if_false,
        divN, val_charge, addN]
      have := ih (n / 2); omega

theorem log2Aux_time : ∀ f n, (log2Aux f n).time ≤ (Nat.log 2 n + 1) * (3 * (sizeN n + 3) ^ 2) := by
  intro f
  induction f with
  | zero => intro n; simp [log2Aux]
  | succ f ih =>
    intro n
    have hs2 : sizeN 2 = 2 := size_two
    have hs1 : sizeN 1 = 1 := size_one
    by_cases h2 : n < 2
    · simp only [log2Aux, time_bind, ltN_time, ltN_val, h2, decide_true, if_true, time_pure]
      have : sizeN n + sizeN 2 + 1 + 0 ≤ 3 * (sizeN n + 3) ^ 2 := by
        rw [hs2]; nlinarith
      nlinarith
    · have h2' : ¬ n < 2 := h2
      simp only [log2Aux, time_bind, ltN_time, ltN_val, h2', decide_false, Bool.false_eq_true,
        if_false, divN, time_charge, val_charge, addN]
      have hq : sizeN (n / 2) ≤ sizeN n := size_mono (Nat.div_le_self n 2)
      have hl : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hr : sizeN (log2Aux f (n / 2)).val ≤ sizeN n := by
        refine size_mono ((le_of_eq_of_le (by rfl) ?_))
        -- the value is at most `n / 2`
        by_cases hf : n / 2 ≤ f
        · rw [log2Aux_val f (n / 2) hf]
          exact (Nat.log_le_self 2 _).trans (Nat.div_le_self n 2)
        · -- fuel too small: the value is still a count of halvings, bounded by the fuel
          exact (log2Aux_le f (n / 2)).trans (by omega)
      have t1 := ih (n / 2)
      have t2 : (Nat.log 2 (n / 2) + 1) * (3 * (sizeN (n / 2) + 3) ^ 2) ≤
          (Nat.log 2 (n / 2) + 1) * (3 * (sizeN n + 3) ^ 2) := by gcongr
      rw [hl]
      have e : (Nat.log 2 (n / 2) + 1 + 1) * (3 * (sizeN n + 3) ^ 2) =
          (Nat.log 2 (n / 2) + 1) * (3 * (sizeN n + 3) ^ 2) + 3 * (sizeN n + 3) ^ 2 := by ring
      rw [hs2] at *
      nlinarith

theorem log2M_time (n : ℕ) : (log2M n).time ≤ (Nat.log 2 n + 1) * (3 * (sizeN n + 3) ^ 2) :=
  log2Aux_time n n

/-- `a^k` by `k` multiplications. -/
def powN (a : ℕ) : ℕ → TimeM ℕ
  | 0 => pure 1
  | k + 1 => do
    let r ← powN a k
    mulN r a

theorem powN_val (a k : ℕ) : (powN a k).val = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powN, mulN, ih, pow_succ]

theorem powN_time (a k : ℕ) : (powN a k).time ≤ k * ((k + 1) * sizeN a + 2) ^ 2 := by
  induction k with
  | zero => simp [powN]
  | succ k ih =>
    simp only [powN, time_bind, mulN, time_charge, powN_val]
    have hs : sizeN (a ^ k) ≤ k * sizeN a + 1 := size_pow_le a k
    have h1 : sizeN (a ^ k) + sizeN a + 1 ≤ (k + 1 + 1) * sizeN a + 2 := by nlinarith
    have h2 : (k + 1) * sizeN a + 2 ≤ (k + 1 + 1) * sizeN a + 2 := by nlinarith
    have h3 := Nat.pow_le_pow_left h1 2
    have h4 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left h2 2)
    nlinarith

/-! ## The parameters -/

/-- **The parameters** `(M, J)` of `isingAlg`, computed with charged operations. -/
def paramsM (n m Δ : ℕ) (ε : ℚ) : TimeM (ℕ × ℕ) := do
  let d ← subN Δ 1
  let d2 ← mulN d d
  let nd ← mulN n d
  let s ← addN nd m
  let D ← mulN 2 s
  let N ← mulN n Δ
  let A ← mulN D D
  let e1 ← mulN 16 d2
  let e2 ← mulN e1 N
  let e3 ← mulN e2 A
  let m1 ← addN m 1
  let E ← mulN e3 m1
  let Eq ← castQ E
  let r ← divQ Eq ε
  let K ← ceilQ r
  let KΔ ← powN K Δ
  let f1 ← mulN 4 d2
  let f2 ← mulN f1 D
  let M ← mulN f2 KΔ
  let L ← log2M K
  let L1 ← addN L 1
  let L2 ← mulN Δ L1
  let L3 ← addN 1 L2
  let J ← mulN d L3
  pure (M, J)

theorem errDen_eq' (n m Δ : ℕ) :
    errDen n m Δ = 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) *
      (2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m))) * (m + 1) := by
  simp only [errDen, portCount, turnBound, dartCount, sq]

/-- **Value of the parameter mirror.** -/
theorem paramsM_val (n m Δ : ℕ) (ε : ℚ) : (paramsM n m Δ ε).val = (Mpar n m Δ ε, Jpar n m Δ ε) := by
  simp only [paramsM, val_bind, subN, mulN, addN, castQ, divQ, ceilQ, val_charge, powN_val,
    log2M_val, val_pure]
  have hK : ⌈((16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) * (2 * (n * (Δ - 1) + m) *
      (2 * (n * (Δ - 1) + m))) * (m + 1) : ℕ) : ℚ) / ε⌉₊ = kPar n m Δ ε := by
    rw [kPar, errDen_eq']
  rw [hK]
  simp only [Mpar, Jpar, Lpar, dartCount, sq]

/-! ## The dart list -/

/-- The list `[0, …, k−1]` (declared primitive: `k` counter increments). -/
def finRangeM (k : ℕ) : TimeM (List (Fin k)) := charge (List.finRange k) ((k + 1) * (sizeN k + 2))

/-- `List.flatMap` with a monadic body (concatenation charged per output cell). -/
def flatMapL {α β : Type} (f : α → TimeM (List β)) (l : List α) : TimeM (List β) := do
  let parts ← mapL f l
  charge parts.flatten ((parts.map List.length).sum + 1)

theorem flatMapL_val {α β : Type} (f : α → TimeM (List β)) (l : List α) :
    (flatMapL f l).val = l.flatMap fun a => (f a).val := by
  simp [flatMapL, mapL_val, List.flatMap_def]

/-- **The dart list** `dartList n m Δ`, by charged maps and concatenations. -/
def dartListM (n m Δ : ℕ) : TimeM (List (XDart (Fin n) (Fin m) Δ)) := do
  let vs ← finRangeM n
  let is ← finRangeM (Δ - 1)
  let es ← finRangeM m
  let inner ← flatMapL (fun v => mapL (fun i => charge (v, i) 1) is) vs
  let el ← mapL (fun p => charge (Sum.inl p : (Fin n × Fin (Δ - 1)) ⊕ Fin m) 1) inner
  let er ← mapL (fun e => charge (Sum.inr e : (Fin n × Fin (Δ - 1)) ⊕ Fin m) 1) es
  let edges ← charge (el ++ er) (el.length + 1)
  flatMapL (fun s => charge [(s, true), (s, false)] 2) edges

theorem dartListM_val (n m Δ : ℕ) : (dartListM n m Δ).val = dartList n m Δ := by
  simp only [dartListM, val_bind, finRangeM, val_charge, flatMapL_val, mapL_val]
  simp [dartList, edgeList, internalList]

theorem nodup_internalList (n Δ : ℕ) : (internalList n Δ).Nodup := by
  unfold internalList
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map fun i j h => by simpa using h, ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun v _ w _ hvw => ?_
  intro p hp hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hq
  exact hvw (congrArg Prod.fst hj).symm

theorem nodup_edgeList (n m Δ : ℕ) : (edgeList n m Δ).Nodup := by
  unfold edgeList
  refine List.Nodup.append ((nodup_internalList n Δ).map Sum.inl_injective)
    ((List.nodup_finRange m).map Sum.inr_injective) ?_
  intro a ha hb
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨e, -, he⟩ := List.mem_map.1 hb
  cases he

/-- **The dart list has no repetitions.** -/
theorem nodup_dartList (n m Δ : ℕ) : (dartList n m Δ).Nodup := by
  unfold dartList
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => by simp, ?_⟩
  refine (nodup_edgeList n m Δ).pairwise_of_forall_ne fun s _ t _ hst => ?_
  intro a ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> exact hst (congrArg Prod.fst h)

end IsingRun

end CriticalCounting.Walks.Cost

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

/-! ## Times of the parameters and of the dart list -/

theorem opN_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    (sizeN a + sizeN b + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
  Nat.pow_le_pow_left (by have := size_mono ha; have := size_mono hb; unfold sizeN; omega) 2

theorem opN_le' {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    sizeN a + sizeN b + 1 ≤ (2 * sizeN B + 1) ^ 2 := by
  have h := size_mono ha
  have h' := size_mono hb
  have : 2 * sizeN B + 1 ≤ (2 * sizeN B + 1) ^ 2 := by nlinarith
  unfold sizeN at *
  omega

/-- A bound for every natural operand of `paramsM` (the sum of all of them). -/
def parBig (n m Δ : ℕ) (ε : ℚ) : ℕ :=
  Δ + n + m + 16 + (Δ - 1) * (Δ - 1) + n * (Δ - 1) + (n * (Δ - 1) + m) +
    2 * (n * (Δ - 1) + m) + n * Δ + 2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m)) +
    16 * ((Δ - 1) * (Δ - 1)) + 16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) +
    16 * ((Δ - 1) * (Δ - 1)) * (n * Δ) * (2 * (n * (Δ - 1) + m) * (2 * (n * (Δ - 1) + m))) +
    (m + 1) + errDen n m Δ + kPar n m Δ ε ^ Δ + 4 * ((Δ - 1) * (Δ - 1)) +
    4 * ((Δ - 1) * (Δ - 1)) * (2 * (n * (Δ - 1) + m)) + Nat.log 2 (kPar n m Δ ε) +
    (Nat.log 2 (kPar n m Δ ε) + 1) + Δ * (Nat.log 2 (kPar n m Δ ε) + 1) +
    (1 + Δ * (Nat.log 2 (kPar n m Δ ε) + 1)) + 4 + 2 + 1

/-- **Time of the parameters.** -/
theorem paramsM_time (n m Δ : ℕ) (ε : ℚ) :
    (paramsM n m Δ ε).time ≤ 22 * (2 * sizeN (parBig n m Δ ε) + 1) ^ 2 +
      3 * (sizeN (errDen n m Δ) + sizeQ ε + 2) ^ 2 +
      Δ * ((Δ + 1) * sizeN (kPar n m Δ ε) + 2) ^ 2 +
      (Nat.log 2 (kPar n m Δ ε) + 1) * (3 * (sizeN (kPar n m Δ ε) + 3) ^ 2) := by
  have hE := errDen_eq' n m Δ
  have hK : ⌈((errDen n m Δ : ℕ) : ℚ) / ε⌉₊ = kPar n m Δ ε := rfl
  simp only [paramsM, time_bind, subN, mulN, addN, castQ, divQ, ceilQ, time_charge, val_charge,
    powN_val, log2M_val, time_pure]
  rw [← hE, hK]
  have tP := powN_time (kPar n m Δ ε) Δ
  have tL := log2M_time (kPar n m Δ ε)
  have hBdef := (rfl : parBig n m Δ ε = parBig n m Δ ε)
  conv at hBdef => rhs; unfold parBig
  have q1 : sizeQ ((errDen n m Δ : ℕ) : ℚ) ≤ sizeN (errDen n m Δ) + 1 := by
    rw [sizeQ_natCast]; rfl
  have q2 := sizeQ_div_le ((errDen n m Δ : ℕ) : ℚ) ε
  generalize sizeQ (((errDen n m Δ : ℕ) : ℚ) / ε) = sd at *
  generalize sizeQ ((errDen n m Δ : ℕ) : ℚ) = se at *
  generalize sizeQ ε = sε at *
  generalize (powN (kPar n m Δ ε) Δ).time = tp at *
  generalize (log2M (kPar n m Δ ε)).time = tl at *
  generalize parBig n m Δ ε = B at *
  generalize Nat.log 2 (kPar n m Δ ε) = L at *
  generalize kPar n m Δ ε = K at *
  generalize errDen n m Δ = E at *
  generalize hdd : Δ - 1 = d at *
  have s1 : sizeN 1 = 1 := by unfold sizeN; decide
  have s2 : sizeN 2 = 2 := by unfold sizeN; decide
  have s4 : sizeN 4 = 3 := by unfold sizeN; decide
  have s16 : sizeN 16 = 5 := by unfold sizeN; decide
  rw [s1, s2, s4, s16]
  have b : ∀ x, x ≤ B → sizeN x ≤ sizeN B := fun x hx => size_mono hx
  have h16 : 5 ≤ sizeN B := s16 ▸ b 16 (by omega)
  have z1 := b Δ (by omega)
  have z2 := b d (by omega)
  have z3 := b n (by omega)
  have z4 := b (n * d) (by omega)
  have z5 := b m (by omega)
  have z6 := b (n * d + m) (by omega)
  have z7 := b (2 * (n * d + m)) (by omega)
  have z8 := b (d * d) (by omega)
  have z9 := b (16 * (d * d)) (by omega)
  have z10 := b (n * Δ) (by omega)
  have z11 := b (16 * (d * d) * (n * Δ)) (by omega)
  have z12 := b (2 * (n * d + m) * (2 * (n * d + m))) (by omega)
  have z13 := b (16 * (d * d) * (n * Δ) * (2 * (n * d + m) * (2 * (n * d + m)))) (by omega)
  have z14 := b (m + 1) (by omega)
  have z15 := b (4 * (d * d)) (by omega)
  have z16 := b (4 * (d * d) * (2 * (n * d + m))) (by omega)
  have z17 := b (K ^ Δ) (by omega)
  have z18 := b L (by omega)
  have z19 := b (L + 1) (by omega)
  have z20 := b (Δ * (L + 1)) (by omega)
  have z21 := b (1 + Δ * (L + 1)) (by omega)
  have hsq : 2 * sizeN B + 1 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.le_self_pow (show (2 : ℕ) ≠ 0 by norm_num) _
  have p2 : (sizeN d + sizeN d + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p3 : (sizeN n + sizeN d + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p5 : (2 + sizeN (n * d + m) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p6 : (sizeN n + sizeN Δ + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p7 : (sizeN (2 * (n * d + m)) + sizeN (2 * (n * d + m)) + 1) ^ 2 ≤
      (2 * sizeN B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p8 : (5 + sizeN (d * d) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p9 : (sizeN (16 * (d * d)) + sizeN (n * Δ) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p10 : (sizeN (16 * (d * d) * (n * Δ)) + sizeN (2 * (n * d + m) * (2 * (n * d + m))) + 1) ^ 2
      ≤ (2 * sizeN B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p12 : (sizeN (16 * (d * d) * (n * Δ) * (2 * (n * d + m) * (2 * (n * d + m)))) +
      sizeN (m + 1) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p17 : (3 + sizeN (d * d) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p18 : (sizeN (4 * (d * d)) + sizeN (2 * (n * d + m)) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p19 : (sizeN (4 * (d * d) * (2 * (n * d + m))) + sizeN (K ^ Δ) + 1) ^ 2 ≤
      (2 * sizeN B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p22 : (sizeN Δ + sizeN (L + 1) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have p24 : (sizeN d + sizeN (1 + Δ * (L + 1)) + 1) ^ 2 ≤ (2 * sizeN B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have q3 : (se + sε + 1) ^ 2 ≤ (sizeN E + sε + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have q4 : (sd + 1) ^ 2 ≤ (sizeN E + sε + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have q5 : sizeN E + 1 ≤ (sizeN E + sε + 2) ^ 2 := by
    have := Nat.le_self_pow (show (2 : ℕ) ≠ 0 by norm_num) (sizeN E + sε + 2); omega
  clear hBdef b
  generalize (2 * sizeN B + 1) ^ 2 = R at *
  generalize (sizeN E + sε + 2) ^ 2 = R' at *
  generalize Δ * ((Δ + 1) * sizeN K + 2) ^ 2 = RP at *
  generalize (L + 1) * (3 * (sizeN K + 3) ^ 2) = RL at *
  linarith

theorem mapL_charge_time {α β : Type} (f : α → β) (k : ℕ) (l : List α) :
    (mapL (fun a => charge (f a) k) l).time = l.length * k + l.length + 1 := by
  rw [mapL_time]
  simp [List.map_const', List.sum_replicate]

theorem flatMapL_time {α β : Type} (f : α → TimeM (List β)) (l : List α) :
    (flatMapL f l).time = (mapL f l).time + ((l.map fun a => (f a).val).map List.length).sum + 1 := by
  simp [flatMapL, mapL_val]; omega

theorem flatMapL_pair_time {α : Type} (l : List α) :
    (flatMapL (fun s => (charge [(s, true), (s, false)] 2 : TimeM (List (α × Bool)))) l).time =
      5 * l.length + 2 := by
  rw [flatMapL_time, mapL_charge_time]
  have : ((l.map fun s => (charge [(s, true), (s, false)] 2 : TimeM (List (α × Bool))).val).map
      List.length).sum = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, val_charge, List.length_cons, List.length_nil] at ih ⊢
      omega
  omega

/-- **Time of the dart list.** -/
theorem dartListM_time (n m Δ : ℕ) : (dartListM n m Δ).time ≤ 30 * (n + m + Δ + 2) ^ 2 := by
  have h1 := size_le_self n
  have h2 := size_le_self (Δ - 1)
  have h3 := size_le_self m
  have e1 : ∀ v : Fin n, (mapL (fun i => (charge (v, i) 1 : TimeM (Fin n × Fin (Δ - 1))))
      (List.finRange (Δ - 1))).time = (Δ - 1) * 1 + (Δ - 1) + 1 := fun v => by
    rw [mapL_charge_time, List.length_finRange]
  have e2 : ∀ v : Fin n, ((mapL (fun i => (charge (v, i) 1 : TimeM (Fin n × Fin (Δ - 1))))
      (List.finRange (Δ - 1))).val).length = Δ - 1 := fun v => by
    simp [mapL_val]
  have hin : ((List.finRange n).flatMap fun v => (mapL (fun i =>
      (charge (v, i) 1 : TimeM (Fin n × Fin (Δ - 1)))) (List.finRange (Δ - 1))).val).length =
      n * (Δ - 1) := by
    rw [List.length_flatMap]
    simp only [e2, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  have t1 : (flatMapL (fun v => mapL (fun i => (charge (v, i) 1 : TimeM (Fin n × Fin (Δ - 1))))
      (List.finRange (Δ - 1))) (List.finRange n)).time ≤ 4 * (n + 1) * (Δ + 1) := by
    rw [flatMapL_time, mapL_time]
    simp only [e1, e2, List.map_map, Function.comp_def, List.map_const', List.length_finRange,
      List.sum_replicate, smul_eq_mul]
    have : (Δ - 1) ≤ Δ := Nat.sub_le Δ 1
    nlinarith
  simp only [dartListM, time_bind, finRangeM, time_charge, val_charge, flatMapL_val]
  generalize hIN : List.flatMap (fun a => (mapL (fun i => (charge (a, i) 1 :
    TimeM (Fin n × Fin (Δ - 1)))) (List.finRange (Δ - 1))).val) (List.finRange n) = IN at *
  rw [flatMapL_pair_time, mapL_charge_time, mapL_charge_time, List.length_append]
  simp only [mapL_val, val_charge, List.length_map, List.length_finRange]
  have hΔ : Δ - 1 ≤ Δ := Nat.sub_le Δ 1
  have hIN' : IN.length ≤ n * Δ := hin ▸ Nat.mul_le_mul_left n hΔ
  unfold sizeN
  nlinarith

end IsingRun

end CriticalCounting.Walks.Cost
