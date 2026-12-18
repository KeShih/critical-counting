import CriticalCounting.Walks.Cost.HCBase
import CriticalCounting.Walks.Average

/-!
# Walks/Cost/HCHerd: cost of the greedy of Lemma 1.1 (`herd`)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1:

> **Lemma 1.1.** Given a finite mixture of vectors of norm at most one in a Hilbert space, one can
> approximate its mean to error `M^{-1/2}` by the uniform average of `M` of the vectors, allowing
> repetitions. Only their Gram matrix and the mixture weights are needed.
> *Proof.* Subtract the mean from each vector. Starting at zero, repeatedly add the centered
> vector that minimizes the new squared norm. …

`hc_herdM M w K` is a monadic mirror of `Walks.herd` (`Walks/Average.lean`) **with tabulation**: the
row sums `R_i = ∑_l w_l K_il`, the column sums `C_j = ∑_l w_l K_lj`, the total
`T = ∑_l ∑_l' w_l w_l' K_ll'` and the centered Gram table `G_ij = K_ij − R_i − C_j + T`
(`= cgram w K i j`) are computed once; the greedy keeps a score table and updates it in `s`
additions per choice.  The pure definition evaluates `cgram` lazily inside closures; the value
theorem `hc_herdM_val` identifies the two (`TimeM.lean`: "the monadic functions may evaluate in a
different (e.g. tabulated) order; only their values are tied to the pure functions").

## Bit lengths

If the weights lie on the grid `(Dw, Bw)` and the Gram table on the grid `(DK, BK)`
(`Bw, BK ≥ 1`), every rational in the computation lies on the grid
`(Dw² DK, (2M+1)(1 + s Bw)² BK)`; its size is at most
`SH = gsz (Dw·Dw·DK) ((2M+1)·((1 + s·Bw)²·BK))` (`herd_cap`).

## Main results

* `hc_argminM_val`, `hc_argminM_time_le`; `herdAuxM_val`, `herdAuxM_time_le`;
* **`hc_herdM_val`**: `(hc_herdM M w K).val = herd M w K`;
* **`hc_herdM_time_le`**: `(hc_herdM M w K).time ≤ tHerd s M SH` with the explicit polynomial
  `tHerd s M S = 2(s(s(s + s² + 2Q) + 1) + 1) + s(s(2s + s² + 3Q) + Q) + (s(s(s² + 2s + 3Q + 1)
  + 1) + 1) + (s(s² + 1) + 1) + (M·tIter s S + 1)`, `Q = (2S+1)²`,
  `tIter s S = s(2s + Q + 1) + 1 + (s(s + s² + 2Q + 1) + 1) + 1`.

## Deviations

* Tabulated evaluation (see above).  Table reads are charged by index (`readF`, `read2`).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks (cgram argminFrom herdAux herd)

variable {s : ℕ}

/-! ## The argmin -/

/-- `argminFrom` with charged reads and comparisons. -/
def hc_argminM (f : Fin s → ℚ) (i₀ : Fin s) : TimeM (Fin s) :=
  foldlL (fun best i => do
    let a ← readF f i
    let b ← readF f best
    let c ← ltQ a b
    pure (if c then i else best)) i₀ (List.finRange s)

@[simp] theorem hc_argminM_val (f : Fin s → ℚ) (i₀ : Fin s) :
    (hc_argminM f i₀).val = argminFrom f i₀ := by
  unfold hc_argminM argminFrom
  rw [foldlL_val _ (fun best i => if f i < f best then i else best)]
  intro b a
  simp [readF]

theorem hc_argminM_time_le (f : Fin s → ℚ) (i₀ : Fin s) {S : ℕ} (hS : ∀ j, sizeQ (f j) ≤ S) :
    (hc_argminM f i₀).time ≤ s * (2 * s + (2 * S + 1) ^ 2 + 1) + 1 := by
  unfold hc_argminM
  have := foldlL_time_le (fun best i => (do
    let a ← readF f i
    let b ← readF f best
    let c ← ltQ a b
    pure (if c then i else best) : TimeM (Fin s))) (c := 2 * s + (2 * S + 1) ^ 2) (fun b a => by
      simp only [time_bind, readF, time_charge, val_charge, ltQ_time, time_pure, add_zero]
      have h1 := a.isLt
      have h2 := b.isLt
      have h3 := opQ_le (hS a) (hS b)
      omega) i₀ (List.finRange s)
  rwa [List.length_finRange] at this

/-! ## The greedy loop -/

/-- `herdAux` with a tabulated score vector. -/
def herdAuxM (G : Fin s → Fin s → ℚ) (i₀ : Fin s) : ℕ → (Fin s → ℚ) → TimeM (List (Fin s))
  | 0, _ => charge [] 1
  | k + 1, sc => do
    let i ← hc_argminM sc i₀
    let sc' ← tabF fun j => do
      let a ← readF sc j
      let g ← read2 G i j
      let b ← mulQ 2 g
      addQ a b
    let r ← herdAuxM G i₀ k sc'
    charge (i :: r) 1

@[simp] theorem herdAuxM_val (G : Fin s → Fin s → ℚ) (i₀ : Fin s) :
    ∀ (k : ℕ) (sc : Fin s → ℚ), (herdAuxM G i₀ k sc).val = herdAux G i₀ k sc
  | 0, _ => rfl
  | k + 1, sc => by
    simp only [herdAuxM, val_bind, val_charge, hc_argminM_val, herdAux, herdAuxM_val G i₀ k]
    rfl

/-- The cost of one greedy choice with all sizes at most `S`. -/
def tIter (s S : ℕ) : ℕ :=
  s * (2 * s + (2 * S + 1) ^ 2 + 1) + 1 + (s * (s + s * s + 2 * (2 * S + 1) ^ 2 + 1) + 1) + 1

theorem tIter_mono (s : ℕ) {S S' : ℕ} (h : S ≤ S') : tIter s S ≤ tIter s S' := by
  unfold tIter; gcongr

theorem three_le_gsz {D B : ℕ} (hD : 0 < D) (hB : 2 ≤ B) : 3 ≤ gsz D B := by
  unfold gsz
  have h1 : Nat.size 2 ≤ Nat.size (B * D) := size_mono (by nlinarith)
  have h2 : Nat.size 1 ≤ Nat.size D := size_mono hD
  have : Nat.size 2 = 2 := by decide
  rw [size_one] at h2
  omega

theorem herdAuxM_time_le (G : Fin s → Fin s → ℚ) (i₀ : Fin s) {D BG : ℕ} (hD : 0 < D)
    (hBG : 1 ≤ BG) (hG : ∀ i j, OnGrid D BG (G i j)) :
    ∀ (k : ℕ) (sc : Fin s → ℚ) (Bs : ℕ), (∀ j, OnGrid D Bs (sc j)) →
      (herdAuxM G i₀ k sc).time ≤ k * tIter s (gsz D (Bs + 2 * k * BG)) + 1
  | 0, _, _, _ => by simp [herdAuxM]
  | k + 1, sc, Bs, hsc => by
    set S := gsz D (Bs + 2 * (k + 1) * BG) with hS
    simp only [herdAuxM, time_bind, time_charge]
    have hsz : ∀ j, sizeQ (sc j) ≤ S := fun j =>
      ((hsc j).sizeQ_le hD).trans (gsz_mono le_rfl (by nlinarith))
    have hGs : ∀ i j, sizeQ (G i j) ≤ S := fun i j =>
      ((hG i j).sizeQ_le hD).trans (gsz_mono le_rfl (by nlinarith))
    have h2s : sizeQ (2 : ℚ) ≤ S := by
      rw [sizeQ_two, hS]; exact three_le_gsz hD (by nlinarith)
    have hgrid2 : ∀ i j, OnGrid D (2 * BG) (2 * G i j) := by
      intro i j
      have := (OnGrid.natCast (D := 1) (n := 2) (B := 2) le_rfl).mul (hG i j)
      rw [one_mul] at this
      exact_mod_cast this
    have h2g : ∀ i j, sizeQ (2 * G i j) ≤ S := fun i j =>
      ((hgrid2 i j).sizeQ_le hD).trans (gsz_mono le_rfl (by nlinarith))
    have h1 := hc_argminM_time_le sc i₀ hsz
    set i := (hc_argminM sc i₀).val
    have h2 := tabF_time_le (fun j => (do
      let a ← readF sc j
      let g ← read2 G i j
      let b ← mulQ 2 g
      addQ a b : TimeM ℚ)) (c := s + s * s + 2 * (2 * S + 1) ^ 2) (fun j => by
        simp only [time_bind, readF, time_charge, val_charge, read2_val, mulQ, addQ]
        have e1 := j.isLt
        have e2 := read2_time_le G i j
        have e3 := opQ_le h2s (hGs i j)
        have e4 := opQ_le (hsz j) (h2g i j)
        omega)
    have hsc' : ∀ j, OnGrid D (Bs + 2 * BG) ((tabF fun j => (do
        let a ← readF sc j
        let g ← read2 G i j
        let b ← mulQ 2 g
        addQ a b : TimeM ℚ)).val j) := by
      intro j
      simp only [tabF_val, val_bind, readF, val_charge, read2_val, mulQ, addQ]
      exact (hsc j).add (hgrid2 i j)
    have h3 := herdAuxM_time_le G i₀ hD hBG hG k _ (Bs + 2 * BG) hsc'
    have e5 : Bs + 2 * BG + 2 * k * BG = Bs + 2 * (k + 1) * BG := by ring
    rw [e5, ← hS] at h3
    have e6 : s * (2 * s + (2 * S + 1) ^ 2 + 1) + 1 + (s * (s + s * s + 2 * (2 * S + 1) ^ 2 + 1) + 1)
        + 1 = tIter s S := rfl
    rw [Nat.succ_mul]
    omega

/-! ## The greedy of Lemma 1.1 -/

/-- Row sums `R_i = ∑_l w_l K_il`. -/
def rowSumsM (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : TimeM (Fin s → ℚ) :=
  tabF fun i => sumF fun l => do
    let a ← readF w l
    let k ← read2 K i l
    mulQ a k

/-- Column sums `C_j = ∑_l w_l K_lj`. -/
def colSumsM (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : TimeM (Fin s → ℚ) :=
  tabF fun j => sumF fun l => do
    let a ← readF w l
    let k ← read2 K l j
    mulQ a k

/-- The total `T = ∑_l ∑_l' w_l w_l' K_ll'`. -/
def totalM (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : TimeM ℚ :=
  sumF fun l => sumF fun l' => do
    let a ← readF w l
    let b ← readF w l'
    let k ← read2 K l l'
    let x ← mulQ a b
    mulQ x k

/-- The centered table `K_ij − R_i − C_j + T`. -/
def centM (K : Fin s → Fin s → ℚ) (R C : Fin s → ℚ) (T : ℚ) : TimeM (Fin s → Fin s → ℚ) :=
  tabF fun i => tabF fun j => do
    let k ← read2 K i j
    let r ← readF R i
    let c ← readF C j
    let x ← subQ k r
    let y ← subQ x c
    addQ y T

/-- The initial scores `G_jj`. -/
def scoreM (G : Fin s → Fin s → ℚ) : TimeM (Fin s → ℚ) := tabF fun j => read2 G j j

@[simp] theorem rowSumsM_val (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (rowSumsM w K).val = fun i => ∑ l, w l * K i l := by
  funext i; simp [rowSumsM, readF, mulQ]

@[simp] theorem colSumsM_val (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (colSumsM w K).val = fun j => ∑ l, w l * K l j := by
  funext j; simp [colSumsM, readF, mulQ]

@[simp] theorem totalM_val (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (totalM w K).val = ∑ l, ∑ l', w l * w l' * K l l' := by
  simp [totalM, readF, mulQ]

@[simp] theorem centM_val (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (centM K (fun i => ∑ l, w l * K i l) (fun j => ∑ l, w l * K l j)
      (∑ l, ∑ l', w l * w l' * K l l')).val = cgram w K := by
  funext i j; simp [centM, readF, subQ, addQ, cgram]

@[simp] theorem scoreM_val (G : Fin s → Fin s → ℚ) : (scoreM G).val = fun j => G j j := rfl

/-- **The greedy of Lemma 1.1** with tabulated centered Gram matrix. -/
def hc_herdM (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : TimeM (List (Fin s)) :=
  if h : 0 < s then do
    let R ← rowSumsM w K
    let C ← colSumsM w K
    let T ← totalM w K
    let G ← centM K R C T
    let sc ← scoreM G
    herdAuxM G ⟨0, h⟩ M sc
  else pure []

@[simp] theorem hc_herdM_val (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (hc_herdM M w K).val = herd M w K := by
  unfold hc_herdM herd
  split_ifs with h
  · rw [val_bind, rowSumsM_val, val_bind, colSumsM_val, val_bind, totalM_val, val_bind,
      centM_val, val_bind, scoreM_val, herdAuxM_val]
  · rfl

/-- The uniform size cap of the greedy. -/
def herdCap (s M Dw Bw DK BK : ℕ) : ℕ := gsz (Dw * Dw * DK) ((2 * M + 1) * ((1 + s * Bw) ^ 2 * BK))

/-- The time bound of the greedy. -/
def tHerd (s M S : ℕ) : ℕ :=
  2 * (s * (s * (s + s * s + 2 * (2 * S + 1) ^ 2) + 1) + 1) +
    s * (s * (2 * s + s * s + 3 * (2 * S + 1) ^ 2) + (2 * S + 1) ^ 2) +
    (s * (s * (s * s + 2 * s + 3 * (2 * S + 1) ^ 2 + 1) + 1 + 1) + 1) + (s * (s * s + 1) + 1) +
    (M * tIter s S + 1)

theorem hc_herdM_time_le (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) {Dw Bw DK BK : ℕ}
    (hDw : 0 < Dw) (hDK : 0 < DK) (hBw : 1 ≤ Bw) (hBK : 1 ≤ BK)
    (hw : ∀ i, OnGrid Dw Bw (w i)) (hK : ∀ i j, OnGrid DK BK (K i j)) :
    (hc_herdM M w K).time ≤ tHerd s M (herdCap s M Dw Bw DK BK) := by
  unfold hc_herdM
  split_ifs with hs
  swap
  · simp
  set SH := herdCap s M Dw Bw DK BK with hSH
  set DG := Dw * Dw * DK with hDG
  set BG := (1 + s * Bw) ^ 2 * BK with hBG
  have hDG0 : 0 < DG := by positivity
  have hs1 : 1 ≤ s := hs
  -- grid facts
  have hDwK1 : 1 ≤ Dw * DK := Nat.mul_pos hDw hDK
  have hDwK_le : Dw * DK ≤ DG := by
    rw [hDG, mul_assoc]; exact Nat.le_mul_of_pos_left _ hDw
  have hDw_le : Dw ≤ DG := by
    refine le_trans ?_ hDwK_le; exact Nat.le_mul_of_pos_right _ hDK
  have hDK_le : DK ≤ DG := by
    rw [hDG]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hDw hDw)
  have hBG1 : (1 + s * Bw) ^ 2 * BK ≤ (2 * M + 1) * ((1 + s * Bw) ^ 2 * BK) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hu2 : 1 + s * Bw ≤ (1 + s * Bw) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hsBw : s * Bw ≤ 1 + s * Bw := by omega
  have hBws : Bw ≤ s * Bw := Nat.le_mul_of_pos_left _ hs
  have huK : (1 + s * Bw) ^ 2 ≤ BG := by rw [hBG]; exact Nat.le_mul_of_pos_right _ hBK
  have hsBwK : s * Bw * BK ≤ BG := by
    rw [hBG]; exact Nat.mul_le_mul_right _ (hsBw.trans hu2)
  have hsB : s * Bw ≤ (1 + s * Bw) ^ 2 := hsBw.trans hu2
  have hcap : ∀ {D B : ℕ}, D ≤ DG → B ≤ BG → gsz D B ≤ SH := fun hD hB =>
    gsz_mono hD (hB.trans hBG1)
  have hQ : ∀ {D B : ℕ} {x : ℚ}, 0 < D → D ≤ DG → B ≤ BG → OnGrid D B x → sizeQ x ≤ SH :=
    fun h0 hD hB hx => (hx.sizeQ_le h0).trans (hcap hD hB)
  have hBw_le : Bw ≤ BG := hBws.trans (hsB.trans huK)
  have hBK_le : BK ≤ BG := by
    rw [hBG]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hwK : ∀ l i, OnGrid (Dw * DK) (Bw * BK) (w l * K i l) := fun l i => (hw l).mul (hK i l)
  have hwK' : ∀ l j, OnGrid (Dw * DK) (Bw * BK) (w l * K l j) := fun l j => (hw l).mul (hK l j)
  have hsBwBK : s * (Bw * BK) ≤ BG := by rw [← mul_assoc]; exact hsBwK
  -- R and C
  have hR : (rowSumsM w K).time ≤ s * (s * (s + s * s + 2 * (2 * SH + 1) ^ 2) + 1) + 1 := by
    refine tabF_time_le _ (c := s * (s + s * s + 2 * (2 * SH + 1) ^ 2)) (fun i => ?_)
    refine (sumF_time_grid _ (D := Dw * DK) (B := Bw * BK) (Nat.mul_pos hDw hDK)
      (c := s + s * s + (2 * SH + 1) ^ 2) (fun l => ?_) (fun l => ?_)).trans ?_
    · simp only [time_bind, readF, time_charge, val_charge, read2_val, mulQ]
      have e1 := l.isLt
      have e2 := read2_time_le K i l
      have e3 := opQ_le (hQ hDw hDw_le hBw_le (hw l)) (hQ hDK hDK_le hBK_le (hK i l))
      omega
    · simp only [val_bind, readF, val_charge, read2_val, mulQ]; exact hwK l i
    · refine Nat.mul_le_mul_left _ ?_
      have := hcap hDwK_le hsBwBK
      have := Nat.pow_le_pow_left (by omega : 2 * gsz (Dw * DK) (s * (Bw * BK)) + 1 ≤ 2 * SH + 1) 2
      omega
  have hC : (colSumsM w K).time ≤ s * (s * (s + s * s + 2 * (2 * SH + 1) ^ 2) + 1) + 1 := by
    refine tabF_time_le _ (c := s * (s + s * s + 2 * (2 * SH + 1) ^ 2)) (fun j => ?_)
    refine (sumF_time_grid _ (D := Dw * DK) (B := Bw * BK) (Nat.mul_pos hDw hDK)
      (c := s + s * s + (2 * SH + 1) ^ 2) (fun l => ?_) (fun l => ?_)).trans ?_
    · simp only [time_bind, readF, time_charge, val_charge, read2_val, mulQ]
      have e1 := l.isLt
      have e2 := read2_time_le K l j
      have e3 := opQ_le (hQ hDw hDw_le hBw_le (hw l)) (hQ hDK hDK_le hBK_le (hK l j))
      omega
    · simp only [val_bind, readF, val_charge, read2_val, mulQ]; exact hwK' l j
    · refine Nat.mul_le_mul_left _ ?_
      have := hcap hDwK_le hsBwBK
      have := Nat.pow_le_pow_left (by omega : 2 * gsz (Dw * DK) (s * (Bw * BK)) + 1 ≤ 2 * SH + 1) 2
      omega
  -- T
  have hww : ∀ l l', OnGrid (Dw * Dw) (Bw * Bw) (w l * w l') := fun l l' => (hw l).mul (hw l')
  have hwwK : ∀ l l', OnGrid DG (Bw * Bw * BK) (w l * w l' * K l l') := fun l l' =>
    (hww l l').mul (hK l l')
  have hsq : (s * Bw) * (s * Bw) ≤ (1 + s * Bw) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hsBw hsBw
  have hBww : Bw * Bw ≤ BG := (Nat.mul_le_mul hBws hBws).trans (hsq.trans huK)
  have hBwwK : s * (s * (Bw * Bw * BK)) ≤ BG := by
    have e : s * (s * (Bw * Bw * BK)) = (s * Bw) * (s * Bw) * BK := by ring
    rw [e, hBG]; exact Nat.mul_le_mul_right _ hsq
  have hBwwK1 : s * (Bw * Bw * BK) ≤ BG := le_trans (Nat.le_mul_of_pos_left _ hs) hBwwK
  have hinner : ∀ l, OnGrid DG (s * (Bw * Bw * BK)) (∑ l', w l * w l' * K l l') := by
    intro l
    rw [Fin.sum_univ_def]
    have := OnGrid.list_sum (l := (List.finRange s).map fun l' => w l * w l' * K l l')
      (fun x hx => by obtain ⟨l', -, rfl⟩ := List.mem_map.mp hx; exact hwwK l l')
    simpa using this
  have hT : (totalM w K).time ≤ s * (s * (2 * s + s * s + 3 * (2 * SH + 1) ^ 2) +
        (2 * SH + 1) ^ 2) := by
    refine (sumF_time_grid _ (D := DG) (B := s * (Bw * Bw * BK)) hDG0
      (c := s * (2 * s + s * s + 3 * (2 * SH + 1) ^ 2)) (fun l => ?_) (fun l => ?_)).trans ?_
    · refine (sumF_time_grid _ (D := DG) (B := Bw * Bw * BK) hDG0
        (c := 2 * s + s * s + 2 * (2 * SH + 1) ^ 2) (fun l' => ?_) (fun l' => ?_)).trans ?_
      · simp only [time_bind, readF, time_charge, val_charge, read2_val, mulQ]
        have e1 := l.isLt
        have e1' := l'.isLt
        have e2 := read2_time_le K l l'
        have e3 := opQ_le (hQ hDw hDw_le hBw_le (hw l)) (hQ hDw hDw_le hBw_le (hw l'))
        have e4 := opQ_le (hQ (Nat.mul_pos hDw hDw)
          (by rw [hDG]; exact Nat.le_mul_of_pos_right _ hDK) hBww (hww l l'))
          (hQ hDK hDK_le hBK_le (hK l l'))
        omega
      · simp only [val_bind, readF, val_charge, read2_val, mulQ]; exact hwwK l l'
      · refine Nat.mul_le_mul_left _ ?_
        have := hcap le_rfl hBwwK1
        have := Nat.pow_le_pow_left (by omega : 2 * gsz DG (s * (Bw * Bw * BK)) + 1 ≤ 2 * SH + 1) 2
        omega
    · simp only [sumF_val, val_bind, readF, val_charge, read2_val, mulQ]
      exact hinner l
    · refine Nat.mul_le_mul_left _ ?_
      have := hcap le_rfl hBwwK
      have := Nat.pow_le_pow_left (by omega : 2 * gsz DG (s * (s * (Bw * Bw * BK))) + 1 ≤
        2 * SH + 1) 2
      omega
  -- values of R, C, T
  have hRv : ∀ i, OnGrid (Dw * DK) (s * (Bw * BK)) (∑ l, w l * K i l) := by
    intro i
    rw [Fin.sum_univ_def]
    have := OnGrid.list_sum (l := (List.finRange s).map fun l => w l * K i l)
      (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx; exact hwK l i)
    simpa using this
  have hCv : ∀ j, OnGrid (Dw * DK) (s * (Bw * BK)) (∑ l, w l * K l j) := by
    intro j
    rw [Fin.sum_univ_def]
    have := OnGrid.list_sum (l := (List.finRange s).map fun l => w l * K l j)
      (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx; exact hwK' l j)
    simpa using this
  have hTv : OnGrid DG (s * (s * (Bw * Bw * BK))) (∑ l, ∑ l', w l * w l' * K l l') := by
    rw [Fin.sum_univ_def]
    have := OnGrid.list_sum (l := (List.finRange s).map fun l => ∑ l', w l * w l' * K l l')
      (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx; exact hinner l)
    simpa using this
  have hdvd1 : DK ∣ DG := ⟨Dw * Dw, by rw [hDG]; ring⟩
  have hdvd2 : Dw * DK ∣ DG := ⟨Dw, by rw [hDG]; ring⟩
  have hKRij : ∀ i j, OnGrid DG (BK + s * (Bw * BK)) (K i j - ∑ l, w l * K i l) := fun i j =>
    ((hK i j).of_dvd hdvd1).sub ((hRv i).of_dvd hdvd2)
  have hKRC : ∀ i j, OnGrid DG (BK + s * (Bw * BK) + s * (Bw * BK))
      (K i j - ∑ l, w l * K i l - ∑ l, w l * K l j) := fun i j =>
    (hKRij i j).sub ((hCv j).of_dvd hdvd2)
  have hBG_eq : BK + s * (Bw * BK) + s * (Bw * BK) + s * (s * (Bw * Bw * BK)) = BG := by
    rw [hBG]; ring
  have hGv : ∀ i j, OnGrid DG BG (cgram w K i j) := by
    intro i j
    have := (hKRC i j).add hTv
    rw [hBG_eq] at this
    exact this
  have hB1 : BK + s * (Bw * BK) ≤ BG := by rw [← hBG_eq]; omega
  have hB2 : BK + s * (Bw * BK) + s * (Bw * BK) ≤ BG := by rw [← hBG_eq]; omega
  -- G table
  have hGt : (centM K (fun i => ∑ l, w l * K i l) (fun j => ∑ l, w l * K l j)
      (∑ l, ∑ l', w l * w l' * K l l')).time ≤
      s * (s * (s * s + 2 * s + 3 * (2 * SH + 1) ^ 2 + 1) + 1 + 1) + 1 := by
    refine tabF_time_le _ (c := s * (s * s + 2 * s + 3 * (2 * SH + 1) ^ 2 + 1) + 1)
      (fun i => ?_)
    refine (tabF_time_le _ (c := s * s + 2 * s + 3 * (2 * SH + 1) ^ 2) (fun j => ?_)).trans
      (by omega)
    simp only [time_bind, readF, time_charge, val_charge, read2_val, subQ, addQ]
    have e1 := i.isLt
    have e1' := j.isLt
    have e2 := read2_time_le K i j
    have e3 := opQ_le (hQ hDK hDK_le hBK_le (hK i j))
      (hQ (Nat.mul_pos hDw hDK) hDwK_le hsBwBK (hRv i))
    have e4 := opQ_le (hQ hDG0 le_rfl hB1 (hKRij i j))
      (hQ (Nat.mul_pos hDw hDK) hDwK_le hsBwBK (hCv j))
    have e5 := opQ_le (hQ hDG0 le_rfl hB2 (hKRC i j)) (hQ hDG0 le_rfl hBwwK hTv)
    omega
  -- the scores and the loop
  have hsc : (scoreM (cgram w K)).time ≤ s * (s * s + 1) + 1 :=
    tabF_time_le _ (c := s * s) (fun j => read2_time_le _ j j)
  have hBG1' : 1 ≤ BG := hBK.trans hBK_le
  have hloop := herdAuxM_time_le (cgram w K) ⟨0, hs⟩ hDG0 hBG1' hGv M (fun j => cgram w K j j) BG
    (fun j => hGv j j)
  have e6 : BG + 2 * M * BG = (2 * M + 1) * ((1 + s * Bw) ^ 2 * BK) := by rw [hBG]; ring
  rw [e6] at hloop
  have e8 : gsz DG ((2 * M + 1) * ((1 + s * Bw) ^ 2 * BK)) = SH := rfl
  rw [e8] at hloop
  -- assemble
  simp only [time_bind, rowSumsM_val, colSumsM_val, totalM_val, centM_val, scoreM_val]
  unfold tHerd
  omega

end CriticalCounting.Walks.Cost
