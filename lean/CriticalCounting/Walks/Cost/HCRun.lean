import CriticalCounting.Walks.Cost.HCBase
import CriticalCounting.Walks.HardCore.SampleGram
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Walks/Cost/HCRun: cost of the directed queries, of `B_h(m)` and of the kernel entries (3.6)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3
("Histories"), §3.1 (the kernel (3.6), "Computing the sample") and §3.3 "Arithmetic":

> **(3.6)** `Φ_t(w)ᵀ Φ_t(w') = B_h(m)`, `B_h(m) = ∑_{j=0}^{min(h,m)} C(m, j)`, where `m` is the
> number of positions at which the two histories carry the same dart.
> All sizes and reciprocal tolerances through this trial are bounded by
> `exp(poly_Δ(1+log((n+2)/ε)))`. All calculations can use rationals.

Monadic mirrors (each with a value theorem and an explicit time bound) of the computable
combinatorial queries of `Walks/HardCore/SampleRun.lean` and `SampleGram.lean`:
`bportM`, `nomCM`, `childCM`, `runCM`, `dartCM`, `agreeCM`, `stepCM`, `bcntCM`; of the binomial
sum `Bker` (`BkerM`, via the multiplicative recurrence of the binomial coefficients); of the
constant `J₀ = 2^d B_k(H+1)` (`J0M`); and of the kernel entry `B_h(m(w, w'))` of (3.6)
(`kerEntryM`, value `(Bker h (agreeC P s0 w w') : ℚ)`, which is the kernel of `Fit.lean` under
`PortInj P` by `agreeC_eq`).

## Graph cost model (a convention of this lane)

Vertices are numbered `0, …, n − 1` (`n = |V|`), the port table is an array of `n(d+1)` entries
and a vertex set is a bitmap of length `n`.  Every *graph primitive* is charged
`gU V d = (n + 1)(d + 2)²`:
* a port lookup `P.nbr v i` (one table access at an index `< n(d+1)`),
* an equality test of vertices, of darts or of optional vertices/darts,
* a membership test `u ∈ S`, an intersection `S ∩ S'` (bitmap `and`),
* the child set `P.childSet st k` (reading at most `d` ports and clearing at most `d + 1` bits of a
  copied bitmap: at most `d(n(d+1)+1) + n + (d+1)n ≤ (n+1)(d+2)²` steps).
Reading letter `j` of a word costs `j + 1` (`readF`).  `Fin` arithmetic on ports
(`succAbove`) is free (ports are `< d + 1`, absorbed in `gU`).

## Main bounds (`n = |V|`, `g = gU V d`)

* `bportM_time_le`: `≤ (2d+3) g`; `nomCM_time_le`: `≤ (2d+4) g`; `childCM_time_le`: `≤ (2d+6) g`;
  `stepCM_time_le`: `≤ (2d+5) g`; `bcntCM_time_le`: `≤ d((2d+5)g + 2) + 2`;
* `runCM_time_le`: a run of length `t` costs `≤ cRun V d t = t((2d+6)g + t + 1)`;
* `agreeCM_time_le`: `≤ (t+1)(2 cRun V d t + g + 2) + 2`;
* `bkerLoop`, `BkerM_val`, `BkerM_time_le`: `B_h(m)` costs `≤ (m+1)·4(4m+8)² + (size h + size m + 1)`;
* `kerEntryM_val`, `kerEntryM_time_le`; the entry is a natural number `≤ 2^{t+1}`
  (`Bker_le_two_pow`), so its size is `≤ t + 3` (`sizeQ_Bker_le`).

## Deviations

* The mirrors follow the pure definitions literally (e.g. `agreeCM` recomputes each dart by a run
  from the root, `O(t²)` child steps); this is an upper bound for any sensible evaluation order.
* `V : Type` (not `Type*`): `TimeM` is `Type`-valued.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Sample

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

/-- The cost of one graph primitive: `(n + 1)(d + 2)²`. -/
def gU (V : Type) [Fintype V] (d : ℕ) : ℕ := (Fintype.card V + 1) * (d + 2) ^ 2

theorem d_le_gU (V : Type) [Fintype V] (d : ℕ) : d + 2 ≤ gU V d := by
  unfold gU
  have h1 : d + 2 ≤ (d + 2) ^ 2 := by nlinarith
  have h2 : (d + 2) ^ 2 ≤ (Fintype.card V + 1) * (d + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem one_le_gU (V : Type) [Fintype V] (d : ℕ) : 1 ≤ gU V d := by
  have := d_le_gU V d; omega

variable (P : PortNumbering G d)

/-! ## Graph primitives -/

/-- Port lookup. -/
def nbrM (v : V) (i : Fin (d + 1)) : TimeM (Option V) := charge (P.nbr v i) (gU V d)

variable (d) in
/-- Membership in a vertex set. -/
def hc_memM (u : V) (S : Finset V) : TimeM Bool := charge (decide (u ∈ S)) (gU V d)

variable (d) in
/-- Intersection of vertex sets. -/
def interM (S S' : Finset V) : TimeM (Finset V) := charge (S ∩ S') (gU V d)

/-- The child set `P.childSet st k`. -/
def childSetM (st : HState V d) (k : Fin d) : TimeM (Finset V) :=
  charge (P.childSet st k) (gU V d)

/-! ## Back ports, nominal moves, children -/

/-- `bport P u x`: the first port of `u` carrying `x`. -/
def bportM (u x : V) : TimeM (Fin (d + 1)) := do
  let r ← findL (fun i => do
    let o ← nbrM P u i
    eqC (gU V d) o (some x)) (List.finRange (d + 1))
  pure (r.getD 0)

@[simp] theorem bportM_val (u x : V) : (bportM P u x).val = bport P u x := by
  simp only [bportM, val_bind, val_pure, findL_val, bport]
  rfl

theorem bportM_time_le (u x : V) : (bportM P u x).time ≤ (2 * d + 3) * gU V d := by
  simp only [bportM, time_bind, time_pure, add_zero]
  have h := findL_time_le (fun i => do
    let o ← nbrM P u i
    eqC (gU V d) o (some x)) (c := 2 * gU V d) (fun i => by
      simp only [time_bind, nbrM, time_charge, eqC_time]; omega) (List.finRange (d + 1))
  rw [List.length_finRange] at h
  have := d_le_gU V d
  nlinarith

/-- The nominal move `nomC P a k`. -/
def nomCM (a : Dart V d) (k : Fin d) : TimeM (Option (Dart V d)) := do
  let o ← nbrM P a.1 (a.2.succAbove k)
  match o with
  | none => pure none
  | some u => do
    let p ← bportM P u a.1
    pure (some (u, p))

@[simp] theorem nomCM_val (a : Dart V d) (k : Fin d) : (nomCM P a k).val = nomC P a k := by
  simp only [nomCM, val_bind, nbrM, val_charge, nomC]
  rcases P.nbr a.1 (a.2.succAbove k) with _ | u
  · rfl
  · simp

theorem nomCM_time_le (a : Dart V d) (k : Fin d) : (nomCM P a k).time ≤ (2 * d + 4) * gU V d := by
  simp only [nomCM, time_bind, nbrM, time_charge, val_charge]
  rcases P.nbr a.1 (a.2.succAbove k) with _ | u
  · simp only [time_pure]; nlinarith [one_le_gU V d]
  · simp only [time_bind, time_pure, add_zero]
    have := bportM_time_le P u a.1
    nlinarith

/-- The child `childC P st k`. -/
def childCM (st : HState V d) (k : Fin d) : TimeM (Option (HState V d)) := do
  let o ← nbrM P st.x (st.inc.succAbove k)
  match o with
  | none => pure none
  | some u => do
    let S' ← childSetM P st k
    let b ← hc_memM d u S'
    if b then do
      let p ← bportM P u st.x
      pure (some ⟨S', u, p⟩)
    else pure none

@[simp] theorem childCM_val (st : HState V d) (k : Fin d) : (childCM P st k).val = childC P st k := by
  simp only [childCM, val_bind, nbrM, val_charge, childC, PortNumbering.slotNbr]
  rcases P.nbr st.x (st.inc.succAbove k) with _ | u
  · rfl
  · simp only [val_bind, childSetM, val_charge, hc_memM, Option.bind_some]
    by_cases h : u ∈ P.childSet st k
    · simp [h]
    · simp [h]

theorem childCM_time_le (st : HState V d) (k : Fin d) :
    (childCM P st k).time ≤ (2 * d + 6) * gU V d := by
  simp only [childCM, time_bind, nbrM, time_charge, val_charge]
  rcases P.nbr st.x (st.inc.succAbove k) with _ | u
  · simp only [time_pure]; nlinarith [one_le_gU V d]
  · simp only [time_bind, childSetM, hc_memM, time_charge, val_charge]
    have := bportM_time_le P u st.x
    by_cases hb : u ∈ P.childSet st k
    · simp only [hb, decide_true, if_true, time_bind, time_pure, add_zero]; nlinarith
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, time_pure, add_zero]; nlinarith

/-! ## Runs, darts, agreement -/

/-- The run `runC P st t w`. -/
def runCM (st : HState V d) : (t : ℕ) → Word d t → TimeM (Option (HState V d))
  | 0, _ => pure (some st)
  | t + 1, w => do
    let o ← runCM st t (Fin.init w)
    match o with
    | none => pure none
    | some st' => do
      let k ← readF w (Fin.last t)
      childCM P st' k

@[simp] theorem runCM_val (st : HState V d) :
    ∀ (t : ℕ) (w : Word d t), (runCM P st t w).val = runC P st t w
  | 0, _ => rfl
  | t + 1, w => by
    simp only [runCM, val_bind, runC, runCM_val st t]
    rcases runC P st t (Fin.init w) with _ | st'
    · rfl
    · simp [readF]

/-- The cost bound of a run of length `t`. -/
def cRun (V : Type) [Fintype V] (d t : ℕ) : ℕ := t * ((2 * d + 6) * gU V d + t + 1)

theorem cRun_mono (V : Type) [Fintype V] (d : ℕ) {t t' : ℕ} (h : t ≤ t') :
    cRun V d t ≤ cRun V d t' := by
  unfold cRun
  exact Nat.mul_le_mul h (by omega)

theorem runCM_time_le (st : HState V d) :
    ∀ (t : ℕ) (w : Word d t), (runCM P st t w).time ≤ cRun V d t
  | 0, _ => by simp [runCM, cRun]
  | t + 1, w => by
    simp only [runCM, time_bind]
    have ih := runCM_time_le st t (Fin.init w)
    have hm : cRun V d t + ((2 * d + 6) * gU V d + t + 2) ≤ cRun V d (t + 1) := by
      unfold cRun; nlinarith
    rcases runCM P st t (Fin.init w) |>.val with _ | st'
    · simp only [time_pure]; omega
    · simp only [time_bind, readF, time_charge, val_charge, Fin.val_last]
      have := childCM_time_le P st' (w (Fin.last t))
      omega

/-- The dart `dartC P st w j`. -/
def dartCM (st : HState V d) {t : ℕ} (w : Word d t) (j : Fin (t + 1)) :
    TimeM (Option (Dart V d)) := do
  let o ← runCM P st j (pre w j (Nat.lt_succ_iff.mp j.isLt))
  pure (o.map fun st' => (st'.x, st'.inc))

@[simp] theorem dartCM_val (st : HState V d) {t : ℕ} (w : Word d t) (j : Fin (t + 1)) :
    (dartCM P st w j).val = dartC P st w j := by
  simp [dartCM, dartC]

theorem dartCM_time_le (st : HState V d) {t : ℕ} (w : Word d t) (j : Fin (t + 1)) :
    (dartCM P st w j).time ≤ cRun V d t := by
  simp only [dartCM, time_bind, time_pure, add_zero]
  exact (runCM_time_le P st _ _).trans (cRun_mono V d (Nat.lt_succ_iff.mp j.isLt))

/-- The number of agreeing positions `agreeC P st w w'`. -/
def agreeCM (st : HState V d) {t : ℕ} (w w' : Word d t) : TimeM ℕ :=
  countL (fun j => do
    let a ← dartCM P st w j
    let b ← dartCM P st w' j
    charge (decide (a.isSome ∧ a = b)) (gU V d)) (List.finRange (t + 1))

@[simp] theorem agreeCM_val (st : HState V d) {t : ℕ} (w w' : Word d t) :
    (agreeCM P st w w').val = agreeC P st w w' := by
  simp only [agreeCM, countL_val, val_bind, dartCM_val, val_charge, agreeC]
  rw [Fin.univ_def]
  rfl

theorem agreeCM_time_le (st : HState V d) {t : ℕ} (w w' : Word d t) :
    (agreeCM P st w w').time ≤ (t + 1) * (2 * cRun V d t + gU V d + 2) + 2 := by
  have h := countL_time_le (fun j : Fin (t + 1) => do
    let a ← dartCM P st w j
    let b ← dartCM P st w' j
    charge (decide (a.isSome ∧ a = b)) (gU V d)) (c := 2 * cRun V d t + gU V d) (fun j => by
      simp only [time_bind, time_charge]
      have h1 := dartCM_time_le P st w j
      have h2 := dartCM_time_le P st w' j
      omega) (List.finRange (t + 1))
  rw [List.length_finRange] at h
  simpa [agreeCM] using h

omit [Fintype V] in
theorem agreeC_le (st : HState V d) {t : ℕ} (w w' : Word d t) : agreeC P st w w' ≤ t + 1 := by
  unfold agreeC
  exact (card_filter_le _ _).trans (by simp)

/-! ## Killed steps and available slots -/

/-- The killed nominal move `stepC P S k e`. -/
def stepCM (S : Finset V) (k : Fin d) (e : Dart V d) : TimeM (Option (Dart V d)) := do
  let o ← nomCM P e k
  match o with
  | none => pure none
  | some c => do
    let b ← hc_memM d c.1 S
    pure (if b then some c else none)

@[simp] theorem stepCM_val (S : Finset V) (k : Fin d) (e : Dart V d) :
    (stepCM P S k e).val = stepC P S k e := by
  simp only [stepCM, val_bind, nomCM_val, stepC]
  rcases nomC P e k with _ | c
  · rfl
  · simp [hc_memM]

theorem stepCM_time_le (S : Finset V) (k : Fin d) (e : Dart V d) :
    (stepCM P S k e).time ≤ (2 * d + 5) * gU V d := by
  simp only [stepCM, time_bind, nomCM_val]
  have := nomCM_time_le P e k
  rcases nomC P e k with _ | c
  · simp only [time_pure]; nlinarith
  · simp only [time_bind, hc_memM, time_charge, time_pure]; nlinarith

/-- The number of available slots `bcntC P S e`. -/
def bcntCM (S : Finset V) (e : Dart V d) : TimeM ℕ :=
  countL (fun i => do
    let o ← stepCM P S i e
    pure o.isSome) (List.finRange d)

omit [Fintype V] [DecidableEq V] in
theorem card_filter_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    #{i | p i} = ((List.finRange n).filter fun i => decide (p i)).length := by
  rw [Fin.univ_def]; rfl

@[simp] theorem bcntCM_val (S : Finset V) (e : Dart V d) : (bcntCM P S e).val = bcntC P S e := by
  simp only [bcntCM, countL_val, val_bind, stepCM_val, val_pure, bcntC]
  rw [card_filter_fin]
  congr 1
  apply List.filter_congr
  intro i _
  simp

theorem bcntCM_time_le (S : Finset V) (e : Dart V d) :
    (bcntCM P S e).time ≤ d * ((2 * d + 5) * gU V d + 2) + 2 := by
  have h := countL_time_le (fun i : Fin d => do
    let o ← stepCM P S i e
    pure o.isSome) (c := (2 * d + 5) * gU V d) (fun i => by
      simp only [time_bind, time_pure, add_zero]
      exact stepCM_time_le P S i e) (List.finRange d)
  rw [List.length_finRange] at h
  simpa [bcntCM] using h

omit [Fintype V] in
theorem bcntC_le (S : Finset V) (e : Dart V d) : bcntC P S e ≤ d := by
  unfold bcntC
  exact (card_filter_le _ _).trans (by simp)

/-! ## Binomial sums `B_h(m)` -/

/-- `2^e` as a natural number (a one followed by `e` zeros). -/
def pow2N (e : ℕ) : TimeM ℕ := charge (2 ^ e) (e + 1)

/-- `(C(m, j), ∑_{i<j} C(m, i))` by `C(m, j+1) = C(m, j)(m − j)/(j + 1)`. -/
def bkerLoop (m : ℕ) : ℕ → TimeM (ℕ × ℕ)
  | 0 => pure (1, 0)
  | j + 1 => do
    let p ← bkerLoop m j
    let S ← addN p.2 p.1
    let r ← subN m j
    let a ← mulN p.1 r
    let c ← divN a (j + 1)
    pure (c, S)

theorem bkerLoop_val (m : ℕ) :
    ∀ j, (bkerLoop m j).val = (m.choose j, ∑ i ∈ range j, m.choose i)
  | 0 => by simp [bkerLoop]
  | j + 1 => by
    simp only [bkerLoop, val_bind, bkerLoop_val m j, addN, subN, mulN, divN, val_charge, val_pure]
    rw [sum_range_succ, Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    rw [← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos j)

theorem bkerLoop_time_le (m : ℕ) :
    ∀ j, j ≤ m + 1 → (bkerLoop m j).time ≤ j * (4 * (4 * m + 8) ^ 2)
  | 0, _ => by simp [bkerLoop]
  | j + 1, hj => by
    simp only [bkerLoop, time_bind, bkerLoop_val m j, addN, subN, mulN, divN, time_charge,
      val_charge, time_pure, add_zero]
    have ih := bkerLoop_time_le m j (by omega)
    have hc : sizeN (m.choose j) ≤ m + 1 := by
      unfold sizeN; rw [Nat.size_le]
      calc m.choose j ≤ 2 ^ m := Nat.choose_le_two_pow m j
        _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hs : sizeN (∑ i ∈ range j, m.choose i) ≤ m + 1 := by
      unfold sizeN; rw [Nat.size_le]
      calc ∑ i ∈ range j, m.choose i ≤ ∑ i ∈ range (m + 1), m.choose i :=
            sum_le_sum_of_subset (range_subset_range.mpr (by omega))
        _ = 2 ^ m := Nat.sum_range_choose m
        _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hm : sizeN m ≤ m := size_le_self m
    have hj' : sizeN j ≤ m + 1 := (size_le_self j).trans (by omega)
    have hj1 : sizeN (j + 1) ≤ m + 1 := (size_le_self _).trans (by omega)
    have hmj : sizeN (m - j) ≤ m := (size_mono (Nat.sub_le m j)).trans hm
    have ha : sizeN (m.choose j * (m - j)) ≤ 2 * m + 1 := by
      unfold sizeN at hc hmj ⊢; have := size_mul_le (m.choose j) (m - j); omega
    have e1 : sizeN (∑ i ∈ range j, m.choose i) + sizeN (m.choose j) + 1 ≤ (4 * m + 8) ^ 2 := by
      nlinarith
    have e2 : sizeN m + sizeN j + 1 ≤ (4 * m + 8) ^ 2 := by nlinarith
    have e3 : (sizeN (m.choose j) + sizeN (m - j) + 1) ^ 2 ≤ (4 * m + 8) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have e4 : (sizeN (m.choose j * (m - j)) + sizeN (j + 1) + 1) ^ 2 ≤ (4 * m + 8) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    rw [Nat.succ_mul]
    omega

/-- `min a b` on `ℕ` (one comparison). -/
def minN (a b : ℕ) : TimeM ℕ := charge (min a b) (sizeN a + sizeN b + 1)

/-- `B_h(m) = ∑_{j ≤ min(h, m)} C(m, j)`. -/
def BkerM (h m : ℕ) : TimeM ℕ := do
  let k ← minN h m
  let p ← bkerLoop m (k + 1)
  pure p.2

@[simp] theorem BkerM_val (h m : ℕ) : (BkerM h m).val = Bker h m := by
  simp [BkerM, minN, bkerLoop_val, Bker]

theorem BkerM_time_le (h m : ℕ) :
    (BkerM h m).time ≤ (m + 1) * (4 * (4 * m + 8) ^ 2) + (sizeN h + sizeN m + 1) := by
  simp only [BkerM, time_bind, minN, time_charge, val_charge, time_pure, add_zero]
  have hj : min h m + 1 ≤ m + 1 := by omega
  have := bkerLoop_time_le m _ hj
  have h2 : (min h m + 1) * (4 * (4 * m + 8) ^ 2) ≤ (m + 1) * (4 * (4 * m + 8) ^ 2) :=
    Nat.mul_le_mul_right _ hj
  omega

theorem Bker_le_two_pow (h m : ℕ) : Bker h m ≤ 2 ^ m := by
  unfold Bker
  calc ∑ j ∈ range (min h m + 1), m.choose j ≤ ∑ j ∈ range (m + 1), m.choose j :=
        sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = 2 ^ m := Nat.sum_range_choose m

theorem sizeQ_Bker_le (h m : ℕ) : sizeQ (Bker h m : ℚ) ≤ m + 2 := by
  rw [sizeQ_natCast]
  have : Nat.size (Bker h m) ≤ m + 1 := by
    rw [Nat.size_le]
    exact (Bker_le_two_pow h m).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  omega

/-! ## The constant `J₀` and the kernel entries (3.6) -/

/-- `J₀ = 2^d B_k(H + 1)`. -/
def J0M (d k H : ℕ) : TimeM ℕ := do
  let b ← BkerM k (H + 1)
  let p ← pow2N d
  mulN p b

@[simp] theorem J0M_val (d k H : ℕ) : (J0M d k H).val = J0 d k H := by
  simp [J0M, pow2N, mulN, J0]

theorem J0_le (d k H : ℕ) : J0 d k H ≤ 2 ^ (d + H + 1) := by
  unfold J0
  rw [show d + H + 1 = d + (H + 1) by ring, pow_add]
  exact Nat.mul_le_mul_left _ (Bker_le_two_pow k (H + 1))

theorem J0M_time_le (d k H : ℕ) :
    (J0M d k H).time ≤ (H + 2) * (4 * (4 * H + 12) ^ 2) + (sizeN k + H + 3) + (d + 1) +
      (2 * d + 2 * H + 4) ^ 2 := by
  simp only [J0M, time_bind, pow2N, time_charge, val_charge, mulN, BkerM_val]
  have h1 := BkerM_time_le k (H + 1)
  have h2 : sizeN (H + 1) ≤ H + 1 := size_le_self _
  have h3 : (H + 1 + 1) * (4 * (4 * (H + 1) + 8) ^ 2) = (H + 2) * (4 * (4 * H + 12) ^ 2) := by
    ring
  have h4 : sizeN (2 ^ d) ≤ d + 1 := by
    unfold sizeN; rw [Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h5 : sizeN (Bker k (H + 1)) ≤ H + 2 := by
    unfold sizeN; rw [Nat.size_le]
    exact (Bker_le_two_pow k (H + 1)).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h6 : (sizeN (2 ^ d) + sizeN (Bker k (H + 1)) + 1) ^ 2 ≤ (2 * d + 2 * H + 4) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- **The kernel entry (3.6)** `B_h(m)` with `m` the number of agreeing positions. -/
def kerEntryM (s0 : HState V d) (h : ℕ) {t : ℕ} (w w' : Word d t) : TimeM ℚ := do
  let m ← agreeCM P s0 w w'
  let b ← BkerM h m
  castQ b

@[simp] theorem kerEntryM_val (s0 : HState V d) (h : ℕ) {t : ℕ} (w w' : Word d t) :
    (kerEntryM P s0 h w w').val = (Bker h (agreeC P s0 w w') : ℚ) := by
  simp [kerEntryM, castQ]

theorem kerEntryM_time_le (s0 : HState V d) (h : ℕ) {t : ℕ} (w w' : Word d t) :
    (kerEntryM P s0 h w w').time ≤ (t + 1) * (2 * cRun V d t + gU V d + 2) + 2 +
      ((t + 2) * (4 * (4 * t + 12) ^ 2) + (sizeN h + t + 2)) + (t + 3) := by
  simp only [kerEntryM, time_bind, agreeCM_val, BkerM_val, castQ, time_charge]
  have h1 := agreeCM_time_le P s0 w w'
  have hm := agreeC_le P s0 w w'
  have h2 := BkerM_time_le h (agreeC P s0 w w')
  have h3 : (agreeC P s0 w w' + 1) * (4 * (4 * agreeC P s0 w w' + 8) ^ 2) ≤
      (t + 2) * (4 * (4 * t + 12) ^ 2) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have h4 : sizeN (agreeC P s0 w w') ≤ t + 1 := (size_le_self _).trans hm
  have h5 : sizeN (Bker h (agreeC P s0 w w')) ≤ t + 2 := by
    unfold sizeN; rw [Nat.size_le]
    exact (Bker_le_two_pow _ _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  omega

end CriticalCounting.Walks.Cost
