import CriticalCounting.Walks.Cost.HCRun
import CriticalCounting.Walks.HardCore.SampleSize

/-!
# Walks/Cost/HCMarkov: cost of the Markov product and of the Gram entries (3.7)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1
"Computing the sample" and §3.3 "Arithmetic" (`paper/critical-counting-walks.tex`):

> For two live prefixes agreeing in `m` positions, put `D' = D_P ∪ D_{P'}`. Their Gram entry is
>   `(B_k(m)/J_0) E[1_{A(D')} 2^{b(a_t, D')}]`,                                          (3.7)
> … This is one Markov product with forbidden vertices and a terminal weight.
> … Markov probabilities have polynomial bit length.

Monadic mirrors with value theorems:
* `mstepM` (`= mstep`, one step of the forward Markov product with merging of equal darts),
  `mrowM` (`= mrow`), `markovCM` (`= markovC`), and **`gramCM` (`= gramC`, the Gram entry (3.7))**.

## Bit lengths ("Markov probabilities have polynomial bit length")

With `L = |V|(d+1)` (the number of darts) and `0 < d`:
* `mrow_grid`: every probability of the killed walk after `r` steps lies on the grid
  `(d^r, (L d)^r)`: it is a multiple of `d^{-r}` of absolute value `≤ (Ld)^r` (crude but
  unconditional: no `PortInj` needed);
* `markovC_grid`: `markovC P S a r` lies on the grid `(d^r, BMk V d r)`, `BMk = L (Ld)^r 2^d`;
* `gramC_grid`: for `J₀ ∈ ℕ`, `J₀ > 0`, the Gram entry lies on the grid
  `(J₀ d^r, 2^{s+1} BMk V d r)`; its size is at most `gsz (J₀ d^r) (2^{s+1} BMk V d r)`
  `≤ size J₀ + (r+1) size d + r size (L d) + s + d + size L + 4` (all polynomial in
  `s, r, d, log n, log J₀`).

## Time bounds (explicit)

* `mstepM_time_le`: a step from a row of length `≤ ℓ` on the grid `(D, B)` costs at most
  `tMstep V d ℓ (sMk d D B ℓ)`;
* `mrowM_time_le`: `r` steps cost at most `r · tMstep V d L (SMk V d r)`;
* `markovCM_time_le`: `markovC` costs at most `tMarkov V d r`;
* **`gramCM_time_le`**: a Gram entry at depth `s` with suffix length `r` costs at most
  `tGram V d s r k (sizeQ J₀)`.

## Deviations

* The mirrors recompute the Markov product for every Gram entry (as the pure definition does);
  the paper's implementation may share work.  This is only an upper bound.
* Equal darts are merged with the charged grouping `groupKL` (quadratic in the row length).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Sample

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
variable (P : PortNumbering G d)

/-! ## One step of the Markov product -/

/-- The moves of one weighted dart through every existing slot leading into `S`. -/
def moveM (S : Finset V) (ex : Dart V d × ℚ) : TimeM (List (Dart V d × ℚ)) := do
  let l ← mapL (fun k => do
    let o ← stepCM P S k ex.1
    match o with
    | none => pure none
    | some c => do
      let q ← divQ ex.2 d
      pure (some (c, q))) (List.finRange d)
  charge (l.filterMap id) (d + 1)

theorem moveM_val (S : Finset V) (ex : Dart V d × ℚ) :
    (moveM P S ex).val =
      (List.finRange d).filterMap fun k => (stepC P S k ex.1).map fun c => (c, ex.2 / d) := by
  simp only [moveM, val_bind, val_charge, mapL_val, List.filterMap_map]
  congr 1
  funext k
  simp only [Function.comp, id, stepCM_val]
  rcases stepC P S k ex.1 with _ | c
  · rfl
  · simp [divQ]

/-- **One step of the Markov product** (`mstep`). -/
def mstepM (S : Finset V) (row : List (Dart V d × ℚ)) : TimeM (List (Dart V d × ℚ)) := do
  let fl ← flatMapL (moveM P S) row
  let g ← groupKL (gU V d) fl
  mapL (fun aL => do
    let s ← sumL (fun x => pure x) aL.2
    pure (aL.1, s)) g

@[simp] theorem mstepM_val (S : Finset V) (row : List (Dart V d × ℚ)) :
    (mstepM P S row).val = mstep P S row := by
  simp only [mstepM, val_bind, flatMapL_val, moveM_val, groupKL_val, mapL_val, sumL_val,
    val_pure, mstep, mergeQ, groupK]
  simp

theorem length_moveM_le (S : Finset V) (ex : Dart V d × ℚ) : (moveM P S ex).val.length ≤ d := by
  rw [moveM_val]
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem length_flat_le (S : Finset V) (row : List (Dart V d × ℚ)) :
    (row.flatMap fun ex => (moveM P S ex).val).length ≤ row.length * d := by
  rw [List.length_flatMap]
  exact hc_sum_map_le_mul row _ fun ex _ => length_moveM_le P S ex

theorem mem_flat {S : Finset V} {row : List (Dart V d × ℚ)} {p : Dart V d × ℚ}
    (h : p ∈ row.flatMap fun ex => (moveM P S ex).val) :
    ∃ ex ∈ row, p.2 = ex.2 / d := by
  obtain ⟨ex, hex, hp⟩ := List.mem_flatMap.mp h
  rw [moveM_val] at hp
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hp
  rcases hc : stepC P S k ex.1 with _ | c
  · rw [hc] at hk; cases hk
  · rw [hc] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    exact ⟨ex, hex, by rw [← hk]⟩

/-- The size cap of one Markov step from a row of length `≤ ℓ` on the grid `(D, B)`. -/
def sMk (d D B ℓ : ℕ) : ℕ := gsz (D * d) (ℓ * d * B) + Nat.size d + 1

/-- The time bound of one Markov step. -/
def tMstep (V : Type) [Fintype V] (d ℓ S : ℕ) : ℕ :=
  ℓ * (d * ((2 * d + 5) * gU V d + (2 * S + 1) ^ 2 + 1) + d + 3) + 1 +
    3 * (ℓ * d + 1) ^ 2 * (gU V d + 2) + ℓ * d * (ℓ * d * (2 * S + 1) ^ 2 + 1) + 1

theorem tMstep_mono (V : Type) [Fintype V] (d : ℕ) {ℓ ℓ' S S' : ℕ} (hℓ : ℓ ≤ ℓ') (hS : S ≤ S') :
    tMstep V d ℓ S ≤ tMstep V d ℓ' S' := by
  unfold tMstep
  gcongr

theorem mstep_grid (hd : 0 < d) (S : Finset V) {row : List (Dart V d × ℚ)} {D B ℓ : ℕ}
    (hg : ∀ ex ∈ row, OnGrid D B ex.2) (hℓ : row.length ≤ ℓ) :
    ∀ ex ∈ mstep P S row, OnGrid (D * d) (ℓ * d * B) ex.2 := by
  intro ex hex
  rw [← mstepM_val] at hex
  simp only [mstepM, val_bind, flatMapL_val, groupKL_val, mapL_val, sumL_val, val_pure] at hex
  obtain ⟨aL, haL, rfl⟩ := List.mem_map.mp hex
  have hmem : ∀ y ∈ aL.2, OnGrid (D * d) B y := by
    intro y hy
    have h1 := mem_groupK (l := row.flatMap fun ex => (moveM P S ex).val) haL y hy
    obtain ⟨ex0, hex0, he⟩ := mem_flat P h1
    simp only at he
    rw [he]
    exact (hg ex0 hex0).div_nat hd
  have hlen : aL.2.length ≤ ℓ * d := by
    refine (length_mem_groupK_le haL).trans ((length_flat_le P S row).trans ?_)
    exact Nat.mul_le_mul_right _ hℓ
  have := OnGrid.list_sum (l := aL.2) hmem
  simp only [List.map_id']
  exact this.mono (by rw [mul_assoc] at *; nlinarith)

theorem mstepM_time_le (hd : 0 < d) (S : Finset V) {row : List (Dart V d × ℚ)} {D B ℓ : ℕ}
    (hD : 0 < D) (hg : ∀ ex ∈ row, OnGrid D B ex.2) (hℓ : row.length ≤ ℓ) :
    (mstepM P S row).time ≤ tMstep V d ℓ (sMk d D B ℓ) := by
  set Sz := sMk d D B ℓ with hSz
  simp only [mstepM, time_bind]
  -- the moves
  have h1 : (flatMapL (moveM P S) row).time ≤
      ℓ * (d * ((2 * d + 5) * gU V d + (2 * Sz + 1) ^ 2 + 1) + d + 3) + 1 := by
    rw [flatMapL_time]
    have hc : ∀ ex ∈ row, (moveM P S ex).time ≤
        d * ((2 * d + 5) * gU V d + (2 * Sz + 1) ^ 2 + 1) + d + 2 := by
      intro ex hex
      have hℓ1 : 1 ≤ ℓ := (List.length_pos_of_mem hex).trans_le hℓ
      have hsz : sizeQ ex.2 ≤ Sz := by
        refine ((hg ex hex).sizeQ_le hD).trans ?_
        have hB : B ≤ ℓ * d * B := Nat.le_mul_of_pos_left B (Nat.mul_pos hℓ1 hd)
        have := gsz_mono (Nat.le_mul_of_pos_right D hd) hB
        rw [hSz]; unfold sMk; omega
      have hszd : sizeQ (d : ℚ) ≤ Sz := by rw [sizeQ_natCast, hSz]; unfold sMk; omega
      simp only [moveM, time_bind, time_charge]
      have := hc_mapL_time_le (fun k => (do
        let o ← stepCM P S k ex.1
        match o with
        | none => pure none
        | some c => do
          let q ← divQ ex.2 d
          pure (some (c, q)) : TimeM (Option (Dart V d × ℚ))))
        (c := (2 * d + 5) * gU V d + (2 * Sz + 1) ^ 2) (fun k => by
          simp only [time_bind, stepCM_val]
          have h2 := stepCM_time_le P S k ex.1
          rcases stepC P S k ex.1 with _ | c
          · simp only [time_pure]; omega
          · simp only [time_bind, divQ, time_charge, time_pure, add_zero]
            have := opQ_le hsz hszd
            omega) (List.finRange d)
      rw [List.length_finRange] at this
      omega
    have := hc_sum_map_le_mul row (fun ex => (moveM P S ex).time) hc
    have h5 := Nat.mul_le_mul_right (d * ((2 * d + 5) * gU V d + (2 * Sz + 1) ^ 2 + 1) + d + 2) hℓ
    rw [Nat.mul_succ]
    omega
  -- the grouping
  have hfl := length_flat_le P S row
  rw [flatMapL_val]
  have h2 := groupKL_time_le (gU V d) (row.flatMap fun ex => (moveM P S ex).val)
  have hfl' : (row.flatMap fun ex => (moveM P S ex).val).length ≤ ℓ * d :=
    hfl.trans (Nat.mul_le_mul_right _ hℓ)
  have h2' : 3 * ((row.flatMap fun ex => (moveM P S ex).val).length + 1) ^ 2 * (gU V d + 2) ≤
      3 * (ℓ * d + 1) ^ 2 * (gU V d + 2) := by gcongr
  -- the sums
  rw [groupKL_val]
  set fl := row.flatMap fun ex => (moveM P S ex).val with hfl_def
  have h3 := mapL_time_le_mem (fun aL : Dart V d × List ℚ => (do
      let s ← sumL (fun x => pure x) aL.2
      pure (aL.1, s) : TimeM (Dart V d × ℚ)))
    ((fl.map Prod.fst).dedup.map fun a => (a, (fl.filter fun p => p.1 = a).map Prod.snd))
    (c := ℓ * d * (2 * Sz + 1) ^ 2) (fun aL haL => by
      simp only [time_bind, time_pure, add_zero]
      have hmem : ∀ y ∈ aL.2, OnGrid (D * d) B (pure y : TimeM ℚ).val := by
        intro y hy
        have h1 := mem_groupK (l := fl) haL y hy
        obtain ⟨ex0, hex0, he⟩ := mem_flat P h1
        simp only at he
        show OnGrid (D * d) B y
        rw [he]
        exact (hg ex0 hex0).div_nat hd
      have hlen : aL.2.length ≤ ℓ * d := (length_mem_groupK_le haL).trans hfl'
      have := sumL_time_grid (fun x => (pure x : TimeM ℚ)) aL.2 (Nat.mul_pos hD hd) (c := 0)
        (fun _ _ => le_rfl) hmem
      refine this.trans ?_
      simp only [zero_add]
      refine Nat.mul_le_mul hlen (Nat.pow_le_pow_left ?_ 2)
      have : gsz (D * d) (aL.2.length * B) ≤ Sz := by
        refine le_trans (gsz_mono le_rfl (Nat.mul_le_mul_right _ hlen)) ?_
        rw [hSz]; unfold sMk; omega
      omega)
  have hgl : ((fl.map Prod.fst).dedup.map fun a =>
      (a, (fl.filter fun p => p.1 = a).map Prod.snd)).length ≤ ℓ * d := by
    rw [List.length_map]
    refine le_trans ?_ hfl'
    have := List.Sublist.length_le (List.dedup_sublist (fl.map Prod.fst))
    simpa using this
  have h3' := h3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hgl) 1)
  unfold tMstep
  omega

/-! ## The killed walk and the Markov product -/

/-- `mrow P S a r`. -/
def mrowM (S : Finset V) (a : Dart V d) : ℕ → TimeM (List (Dart V d × ℚ))
  | 0 => pure [(a, 1)]
  | r + 1 => do
    let row ← mrowM S a r
    mstepM P S row

@[simp] theorem mrowM_val (S : Finset V) (a : Dart V d) :
    ∀ r, (mrowM P S a r).val = mrow P S a r
  | 0 => rfl
  | r + 1 => by simp [mrowM, mrowM_val S a r, mrow]

/-- The number of darts, `L = |V|(d+1)`. -/
abbrev nDart (V : Type) [Fintype V] (d : ℕ) : ℕ := Fintype.card V * (d + 1)

theorem length_mrow_le' (S : Finset V) (a : Dart V d) (r : ℕ) :
    (mrow P S a r).length ≤ nDart V d := by
  classical
  exact length_mrow_le P S a r

omit [DecidableEq V] in
theorem one_le_nDart (a : Dart V d) : 1 ≤ nDart V d := by
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a.1⟩
  unfold nDart; nlinarith

/-- **Markov probabilities on a grid**: after `r` steps every weight is a multiple of `d^{-r}`
of absolute value at most `(L d)^r`. -/
theorem mrow_grid (hd : 0 < d) (S : Finset V) (a : Dart V d) :
    ∀ r, ∀ ex ∈ mrow P S a r, OnGrid (d ^ r) ((nDart V d * d) ^ r) ex.2
  | 0, ex, hex => by
    simp only [mrow, List.mem_singleton] at hex
    subst hex
    simpa using (OnGrid.natCast (D := 1) (B := 1) (n := 1) le_rfl)
  | r + 1, ex, hex => by
    have := mstep_grid P hd S (mrow_grid hd S a r) (length_mrow_le' P S a r) ex hex
    rw [pow_succ, pow_succ']
    exact this.mono (by rw [mul_assoc])

/-- The size cap of the first `r` Markov steps. -/
def SMk (V : Type) [Fintype V] (d r : ℕ) : ℕ :=
  sMk d (d ^ r) ((nDart V d * d) ^ r) (nDart V d)

omit [DecidableEq V] in
theorem SMk_mono (hd : 0 < d) (a : Dart V d) {r r' : ℕ} (h : r ≤ r') : SMk V d r ≤ SMk V d r' := by
  unfold SMk sMk
  have hL := one_le_nDart a
  have h1 : d ^ r ≤ d ^ r' := Nat.pow_le_pow_right hd h
  have h2 : (nDart V d * d) ^ r ≤ (nDart V d * d) ^ r' :=
    Nat.pow_le_pow_right (Nat.mul_pos hL hd) h
  have := gsz_mono (Nat.mul_le_mul_right d h1) (Nat.mul_le_mul_left (nDart V d * d) h2)
  omega

theorem mrowM_time_le (hd : 0 < d) (S : Finset V) (a : Dart V d) :
    ∀ r, (mrowM P S a r).time ≤ r * tMstep V d (nDart V d) (SMk V d r)
  | 0 => by simp [mrowM]
  | r + 1 => by
    simp only [mrowM, time_bind, mrowM_val]
    have ih := mrowM_time_le hd S a r
    have h1 : (mstepM P S (mrow P S a r)).time ≤ tMstep V d (nDart V d) (SMk V d r) :=
      mstepM_time_le P hd S (D := d ^ r) (B := (nDart V d * d) ^ r) (ℓ := nDart V d)
        (by positivity) (mrow_grid P hd S a r) (length_mrow_le' P S a r)
    have h2 : tMstep V d (nDart V d) (SMk V d r) ≤ tMstep V d (nDart V d) (SMk V d (r + 1)) :=
      tMstep_mono V d le_rfl (SMk_mono hd a (Nat.le_succ r))
    have h3 : r * tMstep V d (nDart V d) (SMk V d r) ≤
        r * tMstep V d (nDart V d) (SMk V d (r + 1)) := Nat.mul_le_mul_left _ h2
    rw [Nat.succ_mul]
    omega

/-- **The Markov product of (3.7)** (`markovC`). -/
def markovCM (S : Finset V) (a : Dart V d) (r : ℕ) : TimeM ℚ := do
  let row ← mrowM P S a r
  sumL (fun ex => do
    let b ← bcntCM P S ex.1
    let p ← powQ 2 b
    mulQ ex.2 p) row

@[simp] theorem markovCM_val (S : Finset V) (a : Dart V d) (r : ℕ) :
    (markovCM P S a r).val = markovC P S a r := by
  simp [markovCM, mulQ, markovC]

/-- The magnitude bound of the Markov product: `L (Ld)^r 2^d`. -/
def BMk (V : Type) [Fintype V] (d r : ℕ) : ℕ := nDart V d * ((nDart V d * d) ^ r * 2 ^ d)

omit [Fintype V] in
theorem two_pow_grid (S : Finset V) (e : Dart V d) :
    OnGrid 1 (2 ^ d) ((2 : ℚ) ^ bcntC P S e) := by
  have h : ((2 : ℚ) ^ bcntC P S e) = ((2 ^ bcntC P S e : ℕ) : ℚ) := by push_cast; rfl
  rw [h]
  exact OnGrid.natCast (Nat.pow_le_pow_right (by norm_num) (bcntC_le P S e))

theorem markov_term_grid (hd : 0 < d) (S : Finset V) (a : Dart V d) (r : ℕ)
    {ex : Dart V d × ℚ} (hex : ex ∈ mrow P S a r) :
    OnGrid (d ^ r) ((nDart V d * d) ^ r * 2 ^ d) (ex.2 * 2 ^ bcntC P S ex.1) := by
  have := (mrow_grid P hd S a r ex hex).mul (two_pow_grid P S ex.1)
  rwa [mul_one] at this

/-- **The Markov product on a grid.** -/
theorem markovC_grid (hd : 0 < d) (S : Finset V) (a : Dart V d) (r : ℕ) :
    OnGrid (d ^ r) (BMk V d r) (markovC P S a r) := by
  unfold markovC
  have := OnGrid.list_sum (l := (mrow P S a r).map fun ex => ex.2 * 2 ^ bcntC P S ex.1)
    (D := d ^ r) (B := (nDart V d * d) ^ r * 2 ^ d) (fun x hx => by
      obtain ⟨ex, hex, rfl⟩ := List.mem_map.mp hx
      exact markov_term_grid P hd S a r hex)
  rw [List.length_map] at this
  exact this.mono (Nat.mul_le_mul_right _ (length_mrow_le' P S a r))

/-- The size cap of the terms of the Markov product. -/
def SMk' (V : Type) [Fintype V] (d r : ℕ) : ℕ := gsz (d ^ r) (BMk V d r)

/-- The time bound of `markovC`. -/
def tMarkov (V : Type) [Fintype V] (d r : ℕ) : ℕ :=
  r * tMstep V d (nDart V d) (SMk V d r) +
    nDart V d * (d * ((2 * d + 5) * gU V d + 2) + 2 + d * (3 * d + 6) ^ 2 +
      (2 * SMk' V d r + 1) ^ 2 + (2 * SMk' V d r + 1) ^ 2)

theorem markovCM_time_le (hd : 0 < d) (S : Finset V) (a : Dart V d) (r : ℕ) :
    (markovCM P S a r).time ≤ tMarkov V d r := by
  simp only [markovCM, time_bind, mrowM_val]
  have h1 := mrowM_time_le P hd S a r
  have hL := one_le_nDart a
  have hS' : ∀ ex ∈ mrow P S a r, sizeQ ex.2 ≤ SMk' V d r := by
    intro ex hex
    refine ((mrow_grid P hd S a r ex hex).sizeQ_le (by positivity)).trans (gsz_mono le_rfl ?_)
    unfold BMk
    calc (nDart V d * d) ^ r = 1 * ((nDart V d * d) ^ r * 1) := by ring
      _ ≤ nDart V d * ((nDart V d * d) ^ r * 2 ^ d) := by
        gcongr
        exact Nat.one_le_two_pow
  have hp : ∀ e : Dart V d, sizeQ ((2 : ℚ) ^ bcntC P S e) ≤ SMk' V d r := by
    intro e
    refine ((two_pow_grid P S e).sizeQ_le one_pos).trans ?_
    unfold SMk' gsz BMk
    have : 2 ^ d * 1 ≤ nDart V d * ((nDart V d * d) ^ r * 2 ^ d) * d ^ r := by
      have h1 : 1 ≤ d ^ r := Nat.one_le_pow _ _ hd
      have h2 : 1 ≤ (nDart V d * d) ^ r := Nat.one_le_pow _ _ (Nat.mul_pos hL hd)
      calc 2 ^ d * 1 = 1 * (1 * 2 ^ d) * 1 := by ring
        _ ≤ nDart V d * ((nDart V d * d) ^ r * 2 ^ d) * d ^ r := by gcongr
    have := size_mono this
    have h3 : Nat.size 1 ≤ Nat.size (d ^ r) := size_mono (Nat.one_le_pow _ _ hd)
    omega
  have h2 := sumL_time_grid (fun ex : Dart V d × ℚ => (do
      let b ← bcntCM P S ex.1
      let p ← powQ 2 b
      mulQ ex.2 p : TimeM ℚ)) (mrow P S a r) (D := d ^ r)
    (B := (nDart V d * d) ^ r * 2 ^ d) (by positivity)
    (c := d * ((2 * d + 5) * gU V d + 2) + 2 + d * (3 * d + 6) ^ 2 + (2 * SMk' V d r + 1) ^ 2)
    (fun ex hex => by
      simp only [time_bind, bcntCM_val, powQ_val, mulQ, time_charge]
      have e1 := bcntCM_time_le P S ex.1
      have e2 := powQ_time (2 : ℚ) (bcntC P S ex.1)
      rw [sizeQ_two] at e2
      have hb := bcntC_le P S ex.1
      have e3 : bcntC P S ex.1 * ((bcntC P S ex.1 + 1) * 3 + 3) ^ 2 ≤ d * (3 * d + 6) ^ 2 :=
        Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega) 2)
      have e4 := opQ_le (hS' ex hex) (hp ex.1)
      omega)
    (fun ex hex => by
      simp only [val_bind, bcntCM_val, powQ_val, mulQ, val_charge]
      exact markov_term_grid P hd S a r hex)
  have h4 : gsz (d ^ r) ((mrow P S a r).length * ((nDart V d * d) ^ r * 2 ^ d)) ≤ SMk' V d r :=
    gsz_mono le_rfl (Nat.mul_le_mul_right _ (length_mrow_le' P S a r))
  have h5 := Nat.mul_le_mul (length_mrow_le' P S a r)
    (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega : 2 * gsz (d ^ r)
      ((mrow P S a r).length * ((nDart V d * d) ^ r * 2 ^ d)) + 1 ≤ 2 * SMk' V d r + 1) 2)
      (d * ((2 * d + 5) * gU V d + 2) + 2 + d * (3 * d + 6) ^ 2 + (2 * SMk' V d r + 1) ^ 2))
  unfold tMarkov
  omega

/-! ## The Gram entry (3.7) -/

/-- **The Gram entry (3.7)** (`gramC`). -/
def gramCM (s0 : HState V d) (k : ℕ) (J0 : ℚ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (w w' : Word d s) : TimeM ℚ := do
  let o ← runCM P s0 s w
  let o' ← runCM P s0 s w'
  match o, o' with
  | some st, some st' => do
    let m ← agreeCM P s0 w w'
    let b ← BkerM k m
    let bq ← castQ b
    let x ← divQ bq J0
    let S ← interM d st.S st'.S
    let mk ← markovCM P S a r
    mulQ x mk
  | _, _ => pure 0

@[simp] theorem gramCM_val (s0 : HState V d) (k : ℕ) (J0 : ℚ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (w w' : Word d s) : (gramCM P s0 k J0 a r w w').val = gramC P s0 k J0 a r w w' := by
  simp only [gramCM, val_bind, runCM_val, gramC]
  rcases runC P s0 s w with _ | st <;> rcases runC P s0 s w' with _ | st' <;>
    simp [castQ, divQ, interM, mulQ]

/-- **Gram entries on a grid.** -/
theorem gramC_grid (hd : 0 < d) (s0 : HState V d) (k : ℕ) {J0 : ℕ} (hJ : 0 < J0)
    (a : Dart V d) (r : ℕ) {s : ℕ} (w w' : Word d s) :
    OnGrid (J0 * d ^ r) (2 ^ (s + 1) * BMk V d r) (gramC P s0 k J0 a r w w') := by
  unfold gramC
  rcases runC P s0 s w with _ | st <;> rcases runC P s0 s w' with _ | st'
  · exact OnGrid.zero.mono (Nat.zero_le _)
  · exact OnGrid.zero.mono (Nat.zero_le _)
  · exact OnGrid.zero.mono (Nat.zero_le _)
  · simp only
    have hm := agreeC_le P s0 w w'
    have hB : OnGrid 1 (2 ^ (s + 1)) ((Bker k (agreeC P s0 w w') : ℕ) : ℚ) :=
      OnGrid.natCast ((Bker_le_two_pow k _).trans (Nat.pow_le_pow_right (by norm_num) hm))
    have := (hB.div_nat hJ).mul (markovC_grid P hd (st.S ∩ st'.S) a r)
    rwa [one_mul] at this

/-- The time bound of a Gram entry. -/
def tGram (V : Type) [Fintype V] (d s r k zJ : ℕ) : ℕ :=
  2 * cRun V d s + ((s + 1) * (2 * cRun V d s + gU V d + 2) + 2) +
    ((s + 2) * (4 * (4 * s + 12) ^ 2) + (sizeN k + s + 2)) + (s + 3) +
    (s + zJ + 4) ^ 2 + gU V d + tMarkov V d r + (2 * (s + zJ + 3 + SMk' V d r) + 1) ^ 2

theorem gramCM_time_le (hd : 0 < d) (s0 : HState V d) (k : ℕ) (J0 : ℚ) (a : Dart V d) (r : ℕ)
    {s : ℕ} (w w' : Word d s) :
    (gramCM P s0 k J0 a r w w').time ≤ tGram V d s r k (sizeQ J0) := by
  simp only [gramCM, time_bind, runCM_val]
  have h1 := runCM_time_le P s0 s w
  have h2 := runCM_time_le P s0 s w'
  unfold tGram
  rcases runC P s0 s w with _ | st <;> rcases runC P s0 s w' with _ | st'
  · simp only [time_pure]; omega
  · simp only [time_pure]; omega
  · simp only [time_pure]; omega
  · simp only [time_bind, agreeCM_val, BkerM_val, castQ, divQ, interM, mulQ, time_charge,
      val_charge, markovCM_val]
    have e1 := agreeCM_time_le P s0 w w'
    have hm := agreeC_le P s0 w w'
    have e2 := BkerM_time_le k (agreeC P s0 w w')
    have e3 : (agreeC P s0 w w' + 1) * (4 * (4 * agreeC P s0 w w' + 8) ^ 2) ≤
        (s + 2) * (4 * (4 * s + 12) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have e4 : sizeN (agreeC P s0 w w') ≤ s + 1 := (size_le_self _).trans hm
    have e5 : Nat.size (Bker k (agreeC P s0 w w')) ≤ s + 2 := by
      rw [Nat.size_le]
      exact (Bker_le_two_pow _ _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have e6 : sizeQ ((Bker k (agreeC P s0 w w') : ℕ) : ℚ) ≤ s + 3 := by
      rw [sizeQ_natCast]; omega
    have e7 : (sizeQ ((Bker k (agreeC P s0 w w') : ℕ) : ℚ) + sizeQ J0 + 1) ^ 2 ≤
        (s + sizeQ J0 + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e8 := sizeQ_div_le ((Bker k (agreeC P s0 w w') : ℕ) : ℚ) J0
    have e9 := markovCM_time_le P hd (st.S ∩ st'.S) a r
    have e10 : sizeQ (markovC P (st.S ∩ st'.S) a r) ≤ SMk' V d r :=
      (markovC_grid P hd _ a r).sizeQ_le (by positivity)
    have e11 : (sizeQ (((Bker k (agreeC P s0 w w') : ℕ) : ℚ) / J0) +
        sizeQ (markovC P (st.S ∩ st'.S) a r) + 1) ^ 2 ≤
        (2 * (s + sizeQ J0 + 3 + SMk' V d r) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [sizeN] at *
    omega

end CriticalCounting.Walks.Cost
