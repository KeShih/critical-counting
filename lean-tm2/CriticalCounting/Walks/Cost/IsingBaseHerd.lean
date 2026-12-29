import CriticalCounting.Walks.Cost.IsingBase
import CriticalCounting.Walks.Average

/-!
# Walks/Cost/IsingBaseHerd: cost of the greedy of Lemma 1.1 (`herd`)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1:

> **Lemma 1.1.** Given a finite mixture of vectors of norm at most one in a Hilbert space, one can
> approximate its mean to error `M^{-1/2}` by the uniform average of `M` of the vectors, allowing
> repetitions. Only their Gram matrix and the mixture weights are needed.
> *Proof.* Subtract the mean from each vector. Starting at zero, repeatedly add the centered
> vector that minimizes the new squared norm. … The comparisons use only inner products.

and §2, last paragraph ("All arithmetic and comparisons therefore take polynomial bit time").

## The mirror (`herdM`)

`herdM s M wt Kt` runs the greedy on `s` candidates with the weights stored in the list `wt` and
the Gram matrix stored as the list of rows `Kt` (entry `(i,j)` read at cost `i + j + 2`, `get2`).
It evaluates in a **tabulated order**:
1. the row means `ρ_i = ∑_l w_l K_il` (`rhoM`), the column means `κ_j = ∑_l w_l K_lj` (`kappaM`)
   and `τ = ∑_l w_l ρ_l` (`tauM`, equal to the paper's `∑_{l,l'} w_l w_l' K_ll'`);
2. the centered Gram table `G_ij = K_ij − ρ_i − κ_j + τ` (`cgramTabM`), equal to `cgram w K i j`;
3. the scores `sc_j = G_jj`, and `M` greedy rounds (`herdLoopM`): a charged argmin scan
   (`argminM`, strict comparison, first minimizer) and the score update
   `sc_j ← sc_j + 2 G_ij` along row `i` (`zipUpdM`).

**Value theorem** `herdM_val`: `(herdM s M wt Kt).val = herd M (wOf wt) (KOf Kt)` where
`wOf wt i = wt.getD i 0` and `KOf Kt i j = (Kt.getD i []).getD j 0`.

## Bit sizes and time

If every weight has the clearing witness `(Dw, Bw)` and every Gram entry `(DK, BK)`, then
* `wit_cgram`: every centered entry has the witness `(Dw² DK, BK (Dw + s Bw)²)`;
* every score after `k` rounds has `(Dw² DK, (2k+1) BK (Dw + s Bw)²)`;
* every rational operand of the run has size at most
  `herdZ s M Dw Bw DK BK = size((2M+3)(BK+1)(Dw+(s+1)Bw)²) + size(Dw² DK)`;
* **`herdM_time_le`**: `(herdM s M wt Kt).time ≤ herdCost s M (herdZ …)` with
  `herdCost s M Z = 40 (M+1)(s+1)³ (2Z+1)²`,
  polynomial in `M`, `s` and the witness sizes (the paper's "polynomial bit time").

## Deviations

* The mean term `∑_{l,l'} w_l w_l' K_ll'` is computed as `∑_l w_l ρ_l` (equal value, `O(s)`
  instead of `O(s²)` operations).  Indices are `Fin s`; tables are lists (reads cost the index).
* For `s = 0` the mirror returns `[]` at cost `1`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks
open Finset

/-- Read entry `(i, j)` of a stored matrix (list of rows), cost `i + j + 2`. -/
def get2 (T : List (List ℚ)) (i j : ℕ) : TimeM ℚ := charge ((T.getD i []).getD j 0) (i + j + 2)

@[simp] theorem get2_val (T : List (List ℚ)) (i j : ℕ) :
    (get2 T i j).val = (T.getD i []).getD j 0 := rfl
@[simp] theorem get2_time (T : List (List ℚ)) (i j : ℕ) : (get2 T i j).time = i + j + 2 := rfl
@[simp] theorem getL_val {α : Type} (l : List α) (i : ℕ) (d : α) : (getL l i d).val = l.getD i d :=
  rfl
@[simp] theorem getL_time {α : Type} (l : List α) (i : ℕ) (d : α) : (getL l i d).time = i + 1 :=
  rfl

variable {s : ℕ}

/-- The weights read from a stored list. -/
def wOf (wt : List ℚ) (i : Fin s) : ℚ := wt.getD i 0

/-- The Gram matrix read from a stored list of rows. -/
def KOf (Kt : List (List ℚ)) (i j : Fin s) : ℚ := (Kt.getD i []).getD j 0

theorem get2_KOf (Kt : List (List ℚ)) (i j : Fin s) : (get2 Kt i j).val = KOf Kt i j := rfl
theorem getL_wOf (wt : List ℚ) (i : Fin s) : (getL wt i 0).val = wOf wt i := rfl

theorem getD_map_finRange {α : Type} (f : Fin s → α) (d : α) (i : Fin s) :
    ((List.finRange s).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem zipWith_map_same {α β γ ι : Type} (g : α → β → γ) (a : ι → α) (b : ι → β) (l : List ι) :
    List.zipWith g (l.map a) (l.map b) = l.map fun i => g (a i) (b i) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-! ## The mirror -/

/-- The row means `ρ_i = ∑_l w_l K_il`. -/
def rhoM (s : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) : TimeM (List ℚ) :=
  mapL (fun i : Fin s => sumL (fun l : Fin s => do
      let a ← getL wt l 0
      let k ← get2 Kt i l
      mulQ a k) (List.finRange s)) (List.finRange s)

/-- The column means `κ_j = ∑_l w_l K_lj`. -/
def kappaM (s : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) : TimeM (List ℚ) :=
  mapL (fun j : Fin s => sumL (fun l : Fin s => do
      let a ← getL wt l 0
      let k ← get2 Kt l j
      mulQ a k) (List.finRange s)) (List.finRange s)

/-- The mean term `τ = ∑_l w_l ρ_l`. -/
def tauM (s : ℕ) (wt rho : List ℚ) : TimeM ℚ :=
  sumL (fun l : Fin s => do
    let a ← getL wt l 0
    let r ← getL rho l 0
    mulQ a r) (List.finRange s)

/-- The centered Gram table `G_ij = K_ij − ρ_i − κ_j + τ`. -/
def cgramTabM (s : ℕ) (Kt : List (List ℚ)) (rho kap : List ℚ) (tau : ℚ) :
    TimeM (List (List ℚ)) :=
  mapL (fun i : Fin s => mapL (fun j : Fin s => do
      let k ← get2 Kt i j
      let r ← getL rho i 0
      let q ← getL kap j 0
      let t₁ ← subQ k r
      let t₂ ← subQ t₁ q
      addQ t₂ tau) (List.finRange s)) (List.finRange s)

/-- The argmin scan with a stored score list (strict comparison: the first minimizer wins). -/
def argminM (scl : List ℚ) : List (Fin s) → Fin s × ℚ → TimeM (Fin s × ℚ)
  | [], st => charge st 1
  | i :: l, st => do
    let fi ← getL scl i 0
    let c ← ltQ fi st.2
    argminM scl l (if c then (i, fi) else st)

/-- The score update `sc_j + 2 g_j` along a row. -/
def zipUpdM : List ℚ → List ℚ → TimeM (List ℚ)
  | x :: xs, g :: gs => do
    let t ← mulQ 2 g
    let y ← addQ x t
    let r ← zipUpdM xs gs
    charge (y :: r) 1
  | _, _ => charge [] 1

/-- The greedy rounds on the stored centered table `Gt` and the stored scores. -/
def herdLoopM (Gt : List (List ℚ)) (i₀ : Fin s) : ℕ → List ℚ → TimeM (List (Fin s))
  | 0, _ => charge [] 1
  | k + 1, scl => do
    let f₀ ← getL scl i₀ 0
    let p ← argminM scl (List.finRange s) (i₀, f₀)
    let row ← getL Gt p.1 []
    let scl' ← zipUpdM scl row
    let r ← herdLoopM Gt i₀ k scl'
    charge (p.1 :: r) 1

/-- The run of the greedy from the first index `i₀`. -/
def herdRunM (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) (i₀ : Fin s) :
    TimeM (List (Fin s)) := do
  let rho ← rhoM s wt Kt
  let kap ← kappaM s wt Kt
  let tau ← tauM s wt rho
  let Gt ← cgramTabM s Kt rho kap tau
  let sc ← mapL (fun j : Fin s => get2 Gt j j) (List.finRange s)
  herdLoopM Gt i₀ M sc

/-- **The greedy of Lemma 1.1, tabulated** (mirror of `Walks.herd`). -/
def herdM (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) : TimeM (List (Fin s)) :=
  if h : 0 < s then herdRunM s M wt Kt ⟨0, h⟩ else charge [] 1

/-! ## Values -/

/-- The value of the row means. -/
def rhoV (wt : List ℚ) (Kt : List (List ℚ)) (i : Fin s) : ℚ := ∑ l, wOf wt l * KOf Kt i l

/-- The value of the column means. -/
def kappaV (wt : List ℚ) (Kt : List (List ℚ)) (j : Fin s) : ℚ := ∑ l, wOf wt l * KOf Kt l j

theorem rhoM_val (wt : List ℚ) (Kt : List (List ℚ)) :
    (rhoM s wt Kt).val = (List.finRange s).map (rhoV wt Kt) := by
  simp only [rhoM, mapL_val, sumL_val, val_bind, getL_val, get2_val, mulQ_val]
  refine List.map_congr_left fun i _ => ?_
  rw [rhoV, Fin.sum_univ_def]
  rfl

theorem kappaM_val (wt : List ℚ) (Kt : List (List ℚ)) :
    (kappaM s wt Kt).val = (List.finRange s).map (kappaV wt Kt) := by
  simp only [kappaM, mapL_val, sumL_val, val_bind, getL_val, get2_val, mulQ_val]
  refine List.map_congr_left fun i _ => ?_
  rw [kappaV, Fin.sum_univ_def]
  rfl

theorem tauM_val (wt : List ℚ) (Kt : List (List ℚ)) :
    (tauM s wt ((List.finRange s).map (rhoV wt Kt))).val =
      ∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l' := by
  simp only [tauM, sumL_val, val_bind, getL_val, mulQ_val, getD_map_finRange]
  rw [← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rhoV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp only [wOf]
  ring

theorem cgramTabM_val (wt : List ℚ) (Kt : List (List ℚ)) :
    (cgramTabM s Kt ((List.finRange s).map (rhoV wt Kt)) ((List.finRange s).map (kappaV wt Kt))
      (∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l')).val =
      (List.finRange s).map fun i => (List.finRange s).map fun j => cgram (wOf wt) (KOf Kt) i j := by
  simp only [cgramTabM, mapL_val, val_bind, get2_val, getL_val, subQ_val, addQ_val,
    getD_map_finRange]
  refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
  simp only [cgram, rhoV, kappaV, KOf]

theorem argminM_val (scl : List ℚ) (f : Fin s → ℚ) (hscl : ∀ i : Fin s, scl.getD i 0 = f i)
    (l : List (Fin s)) (st : Fin s × ℚ) (hst : st.2 = f st.1) :
    (argminM scl l st).val =
      (l.foldl (fun best i => if f i < f best then i else best) st.1,
        f (l.foldl (fun best i => if f i < f best then i else best) st.1)) := by
  induction l generalizing st with
  | nil => obtain ⟨b, x⟩ := st; simp only at hst; simp [argminM, hst]
  | cons i l ih =>
    simp only [argminM, val_bind, getL_val, ltQ_val, hscl, hst, List.foldl_cons]
    rw [ih]
    · by_cases h : f i < f st.1 <;> simp [h]
    · by_cases h : f i < f st.1 <;> simp [h, hst]

theorem zipUpdM_val (xs gs : List ℚ) :
    (zipUpdM xs gs).val = List.zipWith (fun x g => x + 2 * g) xs gs := by
  induction xs generalizing gs with
  | nil => cases gs <;> rfl
  | cons x xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs => simp [zipUpdM, ih]

theorem herdLoopM_succ_val (Gt : List (List ℚ)) (i₀ : Fin s) (k : ℕ) (scl : List ℚ) :
    (herdLoopM Gt i₀ (k + 1) scl).val =
      (argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).val.1 ::
        (herdLoopM Gt i₀ k (zipUpdM scl
          (Gt.getD (argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).val.1 [])).val).val :=
  rfl

theorem herdLoopM_val (G : Fin s → Fin s → ℚ) (i₀ : Fin s) (k : ℕ) (sc : Fin s → ℚ) :
    (herdLoopM ((List.finRange s).map fun i => (List.finRange s).map (G i)) i₀ k
      ((List.finRange s).map sc)).val = herdAux G i₀ k sc := by
  induction k generalizing sc with
  | zero => rfl
  | succ k ih =>
    have hmin := argminM_val ((List.finRange s).map sc) sc (getD_map_finRange sc 0)
      (List.finRange s) (i₀, sc i₀) rfl
    rw [herdLoopM_succ_val, getD_map_finRange, hmin, getD_map_finRange, zipUpdM_val,
      zipWith_map_same, ih]
    rfl

theorem herdRunM_val_eq (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) (i₀ : Fin s) :
    (herdRunM s M wt Kt i₀).val =
      (herdLoopM (cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
          (tauM s wt (rhoM s wt Kt).val).val).val i₀ M
        (mapL (fun j : Fin s => get2 (cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
          (tauM s wt (rhoM s wt Kt).val).val).val j j) (List.finRange s)).val).val :=
  rfl

theorem herdRunM_time_eq (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) (i₀ : Fin s) :
    (herdRunM s M wt Kt i₀).time =
      (rhoM s wt Kt).time + ((kappaM s wt Kt).time + ((tauM s wt (rhoM s wt Kt).val).time +
        ((cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
          (tauM s wt (rhoM s wt Kt).val).val).time +
        ((mapL (fun j : Fin s => get2 (cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
          (tauM s wt (rhoM s wt Kt).val).val).val j j) (List.finRange s)).time +
        (herdLoopM (cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
          (tauM s wt (rhoM s wt Kt).val).val).val i₀ M
          (mapL (fun j : Fin s => get2 (cgramTabM s Kt (rhoM s wt Kt).val (kappaM s wt Kt).val
            (tauM s wt (rhoM s wt Kt).val).val).val j j) (List.finRange s)).val).time)))) :=
  rfl

theorem diag_val (s : ℕ) (G : Fin s → Fin s → ℚ) :
    (mapL (fun j : Fin s => get2 ((List.finRange s).map fun i => (List.finRange s).map (G i)) j j)
      (List.finRange s)).val = (List.finRange s).map fun j => G j j := by
  simp only [mapL_val, get2_val, getD_map_finRange]

theorem herdRunM_val (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) (i₀ : Fin s) :
    (herdRunM s M wt Kt i₀).val =
      herdAux (cgram (wOf wt) (KOf Kt)) i₀ M (fun j => cgram (wOf wt) (KOf Kt) j j) := by
  rw [herdRunM_val_eq, rhoM_val, kappaM_val, tauM_val, cgramTabM_val]
  rw [diag_val s (cgram (wOf wt) (KOf Kt))]
  exact herdLoopM_val (cgram (wOf wt) (KOf Kt)) i₀ M _

/-- **Value of the herd mirror.** -/
theorem herdM_val (s M : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) :
    (herdM s M wt Kt).val = herd M (wOf wt) (KOf Kt) := by
  by_cases hs : 0 < s
  · rw [herdM, dif_pos hs, herd, dif_pos hs]
    exact herdRunM_val s M wt Kt ⟨0, hs⟩
  · rw [herdM, dif_neg hs, herd, dif_neg hs]
    rfl

/-! ## Bit sizes -/

section Sizes

variable {wt : List ℚ} {Kt : List (List ℚ)} {Dw Bw DK BK : ℕ}

theorem Wit.congr_D {x : ℚ} {D D' B : ℕ} (h : Wit x D B) (hD : D = D') : Wit x D' B := hD ▸ h

theorem wit_rhoV (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) (hDw : 0 < Dw) (hDK : 0 < DK) (i : Fin s) :
    Wit (rhoV wt Kt i) (Dw * DK) (s * (Bw * BK)) := by
  have := Wit.finset_sum (s := (univ : Finset (Fin s))) (hD := Nat.mul_pos hDw hDK)
    (f := fun l => wOf wt l * KOf Kt i l) fun l _ => (hw l).mul (hK i l)
  simpa [rhoV] using this

theorem wit_kappaV (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) (hDw : 0 < Dw) (hDK : 0 < DK) (j : Fin s) :
    Wit (kappaV wt Kt j) (Dw * DK) (s * (Bw * BK)) := by
  have := Wit.finset_sum (s := (univ : Finset (Fin s))) (hD := Nat.mul_pos hDw hDK)
    (f := fun l => wOf wt l * KOf Kt l j) fun l _ => (hw l).mul (hK l j)
  simpa [kappaV] using this

theorem wit_tau (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) (hDw : 0 < Dw) (hDK : 0 < DK) :
    Wit (∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l') (Dw ^ 2 * DK)
      (s * (s * (Bw * Bw * BK))) := by
  have hp : 0 < Dw * Dw * DK := Nat.mul_pos (Nat.mul_pos hDw hDw) hDK
  have := Wit.finset_sum (s := (univ : Finset (Fin s))) (hD := hp)
    (f := fun l => ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l') fun l _ => by
      have := Wit.finset_sum (s := (univ : Finset (Fin s))) (hD := hp)
        (f := fun l' => wOf wt l * wOf wt l' * KOf Kt l l') fun l' _ =>
          ((hw l).mul (hw l')).mul (hK l l')
      simpa using this
  simp only [card_univ, Fintype.card_fin] at this
  exact this.congr_D (by ring)

/-- **Centered Gram entries**: witness `(Dw² DK, BK (Dw + s Bw)²)`. -/
theorem wit_cgram (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) (hDw : 0 < Dw) (hDK : 0 < DK) (i j : Fin s) :
    Wit (cgram (wOf wt) (KOf Kt) i j) (Dw ^ 2 * DK) (BK * (Dw + s * Bw) ^ 2) := by
  have hDw2 : 0 < Dw ^ 2 := pow_pos hDw 2
  have hk := ((hK i j).scale hDw2).congr_D (show DK * Dw ^ 2 = Dw ^ 2 * DK by ring)
  have hr := ((wit_rhoV hw hK hDw hDK i).scale hDw).congr_D
    (show Dw * DK * Dw = Dw ^ 2 * DK by ring)
  have hq := ((wit_kappaV hw hK hDw hDK j).scale hDw).congr_D
    (show Dw * DK * Dw = Dw ^ 2 * DK by ring)
  have ht := wit_tau hw hK hDw hDK
  have := ((hk.sub hr).sub hq).add ht
  unfold cgram
  exact this.mono (le_of_eq (by ring))

/-- The common "dominating" parameters of the herd run. -/
def herdP (s Dw Bw : ℕ) : ℕ := Dw + (s + 1) * Bw

/-- The dominating numerator bound. -/
def herdB (s M Dw Bw BK : ℕ) : ℕ := (2 * M + 3) * ((BK + 1) * herdP s Dw Bw ^ 2)

/-- **The size bound of every rational in the herd run.** -/
def herdZ (s M Dw Bw DK BK : ℕ) : ℕ := Nat.size (herdB s M Dw Bw BK) + Nat.size (Dw ^ 2 * DK)

/-- **The time bound of the herd mirror.** -/
def herdCost (s M Z : ℕ) : ℕ := 40 * (M + 1) * (s + 1) ^ 3 * (2 * Z + 1) ^ 2

end Sizes

/-! ## Time -/

section Time

theorem sum_finRange_le (s : ℕ) (f : Fin s → ℕ) (X : ℕ) (h : ∀ i, f i ≤ X) :
    ((List.finRange s).map f).sum ≤ s * X := by
  have := sum_map_le_mul (List.finRange s) f X fun i _ => h i
  simpa using this

/-- Time of a `sumL` over `Fin s` whose summands and suffix sums have size `≤ Z` and whose
summand times are `≤ X`. -/
theorem sumL_finRange_time (s : ℕ) (f : Fin s → TimeM ℚ) (X Z : ℕ)
    (ht : ∀ i, (f i).time ≤ X) (hx : ∀ i, sizeQ (f i).val ≤ Z)
    (hs : ∀ j, sizeQ (((List.finRange s).drop j).map fun a => (f a).val).sum ≤ Z) :
    (sumL f (List.finRange s)).time ≤ s * X + s * (2 * Z + 1) ^ 2 := by
  have := sumL_time_le f (List.finRange s) Z (fun a _ => hx a) hs
  have h2 := sum_finRange_le s (fun a => (f a).time) X ht
  simp only [List.length_finRange] at this
  omega

/-- Suffix sums of witnessed summands over `Fin s`. -/
theorem wit_suffix (s : ℕ) (f : Fin s → ℚ) {D B : ℕ} (hD : 0 < D) (h : ∀ i, Wit (f i) D B)
    (j : ℕ) : Wit (((List.finRange s).drop j).map f).sum D (s * B) := by
  have := Wit.list_sum hD (l := ((List.finRange s).drop j).map f) (B := B) fun y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact h a
  refine this.mono (Nat.mul_le_mul_right _ ?_)
  simp

theorem argminM_time_le (scl : List ℚ) (Z : ℕ) (hZ : ∀ i : Fin s, sizeQ (scl.getD i 0) ≤ Z)
    (l : List (Fin s)) (st : Fin s × ℚ) (hst : sizeQ st.2 ≤ Z) :
    (argminM scl l st).time ≤ l.length * (s + (2 * Z + 1) ^ 2) + 1 := by
  induction l generalizing st with
  | nil => simp [argminM]
  | cons i l ih =>
    have hX : ∀ c : Bool, sizeQ (if c = true then (i, scl.getD i 0) else st).2 ≤ Z := by
      intro c; split_ifs; exacts [hZ i, hst]
    have h2 := op_le (hZ i) hst
    have h3 : (i : ℕ) + 1 ≤ s := i.isLt
    simp only [argminM, time_bind, getL_time, ltQ_time, getL_val, ltQ_val, List.length_cons]
    obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
    rw [← hR] at h2 ih ⊢
    calc (i : ℕ) + 1 + ((sizeQ (scl.getD i 0) + sizeQ st.2 + 1) ^ 2 + _)
        ≤ (i : ℕ) + 1 + ((sizeQ (scl.getD i 0) + sizeQ st.2 + 1) ^ 2 +
          (l.length * (s + R) + 1)) := by gcongr; exact ih _ (hX _)
      _ ≤ (l.length + 1) * (s + R) + 1 := by
          have e : (l.length + 1) * (s + R) = l.length * (s + R) + s + R := by ring
          omega

theorem zipUpdM_time_le (Z : ℕ) (xs gs : List ℚ) (hx : ∀ x ∈ xs, sizeQ x ≤ Z)
    (hg : ∀ g ∈ gs, sizeQ g ≤ Z ∧ sizeQ (2 * g) ≤ Z) (h2 : sizeQ (2 : ℚ) ≤ Z) :
    (zipUpdM xs gs).time ≤ xs.length * (2 * (2 * Z + 1) ^ 2 + 1) + 1 := by
  induction xs generalizing gs with
  | nil => cases gs <;> simp [zipUpdM]
  | cons x xs ih =>
    cases gs with
    | nil => simp [zipUpdM]
    | cons g gs =>
      simp only [zipUpdM, time_bind, mulQ_time, addQ_time, time_charge, mulQ_val,
        List.length_cons]
      have h1 := ih gs (fun y hy => hx y (List.mem_cons_of_mem x hy))
        (fun y hy => hg y (List.mem_cons_of_mem g hy))
      have hgs := hg g List.mem_cons_self
      have o1 := op_le h2 hgs.1
      have o2 := op_le (hx x List.mem_cons_self) hgs.2
      nlinarith

end Time

/-! ### Time of the whole run -/

section RunTime

theorem herdLoopM_succ_time (Gt : List (List ℚ)) (i₀ : Fin s) (k : ℕ) (scl : List ℚ) :
    (herdLoopM Gt i₀ (k + 1) scl).time =
      ((i₀ : ℕ) + 1) + ((argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).time +
        (((argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).val.1 : ℕ) + 1 +
          ((zipUpdM scl (Gt.getD (argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).val.1 [])).time +
            ((herdLoopM Gt i₀ k (zipUpdM scl
              (Gt.getD (argminM scl (List.finRange s) (i₀, scl.getD i₀ 0)).val.1 [])).val).time +
              1)))) :=
  rfl

theorem herdLoopM_time_le (G : Fin s → Fin s → ℚ) (i₀ : Fin s) {M DG BG Z : ℕ}
    (hG : ∀ i j, Wit (G i j) DG BG)
    (hZ : ∀ {y : ℚ} {B : ℕ}, Wit y DG B → B ≤ (2 * M + 3) * BG → sizeQ y ≤ Z)
    (h2 : sizeQ (2 : ℚ) ≤ Z) (k j : ℕ) (hjk : j + k ≤ M) (sc : Fin s → ℚ)
    (hsc : ∀ i, Wit (sc i) DG ((2 * j + 1) * BG)) :
    (herdLoopM ((List.finRange s).map fun i => (List.finRange s).map (G i)) i₀ k
      ((List.finRange s).map sc)).time ≤
        k * (s * s + 3 * s * (2 * Z + 1) ^ 2 + 3 * s + 4) + 1 := by
  induction k generalizing j sc with
  | zero => simp [herdLoopM]
  | succ k ih =>
    obtain ⟨R, hR⟩ : ∃ R, R = (2 * Z + 1) ^ 2 := ⟨_, rfl⟩
    rw [← hR] at ih ⊢
    have hsz : ∀ i, sizeQ (sc i) ≤ Z := fun i => hZ (hsc i) (Nat.mul_le_mul_right _ (by omega))
    have hmin := argminM_val ((List.finRange s).map sc) sc (getD_map_finRange sc 0)
      (List.finRange s) (i₀, sc i₀) rfl
    have tmin := argminM_time_le ((List.finRange s).map sc) Z
      (fun i => by rw [getD_map_finRange]; exact hsz i) (List.finRange s) (i₀, sc i₀) (hsz i₀)
    rw [List.length_finRange, ← hR] at tmin
    obtain ⟨i, hi⟩ : ∃ i, i = (List.finRange s).foldl
        (fun best i => if sc i < sc best then i else best) i₀ := ⟨_, rfl⟩
    rw [← hi] at hmin
    have tupd := zipUpdM_time_le Z ((List.finRange s).map sc) ((List.finRange s).map (G i))
      (fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact hsz a)
      (fun g hg => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
        refine ⟨hZ (hG i a) (by nlinarith), ?_⟩
        have := ((Wit.natCast 2).mul (hG i a)).congr_D (one_mul DG)
        simp only [Nat.cast_ofNat] at this
        exact hZ this (by nlinarith)) h2
    rw [List.length_map, List.length_finRange, ← hR] at tupd
    have hnext : ∀ a, Wit (sc a + 2 * G i a) DG ((2 * (j + 1) + 1) * BG) := by
      intro a
      have := (hsc a).add (((Wit.natCast 2).mul (hG i a)).congr_D (one_mul DG))
      simp only [Nat.cast_ofNat] at this
      exact this.mono (le_of_eq (by ring))
    have hrec := ih (j + 1) (by omega) (fun a => sc a + 2 * G i a) hnext
    rw [herdLoopM_succ_time, getD_map_finRange, hmin, getD_map_finRange, zipUpdM_val,
      zipWith_map_same]
    simp only
    have hi0 : (i₀ : ℕ) + 1 ≤ s := i₀.isLt
    have hi1 : (i : ℕ) + 1 ≤ s := i.isLt
    have e : (k + 1) * (s * s + 3 * s * R + 3 * s + 4) =
        k * (s * s + 3 * s * R + 3 * s + 4) + s * (s + R) + s * (2 * R + 1) + 2 * s + 4 := by ring
    omega

/-- The size facts shared by the pieces of `herdM_time_le`. -/
structure HerdDom (s : ℕ) (wt : List ℚ) (Kt : List (List ℚ)) (Dw Bw DK BK DG Bq Z : ℕ) :
    Prop where
  hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw
  hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK
  hDw : 0 < Dw
  hDK : 0 < DK
  dom : ∀ {y : ℚ} {D' B' : ℕ}, Wit y D' B' → D' ≤ DG → B' ≤ Bq → sizeQ y ≤ Z
  d1 : Dw ≤ DG
  d2 : DK ≤ DG
  d3 : Dw * DK ≤ DG
  d4 : Dw ^ 2 * DK = DG
  b1 : Bw ≤ Bq
  b2 : BK ≤ Bq
  b3 : Bw * BK ≤ Bq
  b4 : s * (Bw * BK) ≤ Bq
  b5 : Bw * (s * (Bw * BK)) ≤ Bq
  b6 : s * (Bw * (s * (Bw * BK))) ≤ Bq
  b7 : s * (s * (Bw * Bw * BK)) ≤ Bq
  b8 : BK * Dw ^ 2 + s * (Bw * BK) * Dw + s * (Bw * BK) * Dw ≤ Bq

variable {wt : List ℚ} {Kt : List (List ℚ)} {Dw Bw DK BK DG Bq Z : ℕ}

theorem rhoM_time_le (H : HerdDom s wt Kt Dw Bw DK BK DG Bq Z) :
    (rhoM s wt Kt).time ≤ s * (s * (3 * s + (2 * Z + 1) ^ 2) + s * (2 * Z + 1) ^ 2) + s + 1 := by
  unfold rhoM
  rw [mapL_time]
  have : ∀ i : Fin s, (sumL (fun l : Fin s => do
      let a ← getL wt l 0
      let k ← get2 Kt i l
      mulQ a k) (List.finRange s)).time ≤
        s * (3 * s + (2 * Z + 1) ^ 2) + s * (2 * Z + 1) ^ 2 := by
    intro i
    refine sumL_finRange_time s _ (3 * s + (2 * Z + 1) ^ 2) Z (fun l => ?_) (fun l => ?_)
      (fun j => ?_)
    · simp only [time_bind, getL_time, get2_time, mulQ_time, getL_val, get2_val]
      have := op_le (H.dom (H.hw l) H.d1 H.b1) (H.dom (H.hK i l) H.d2 H.b2)
      have h1 : (l : ℕ) + 1 ≤ s := l.isLt
      have h2 : (i : ℕ) + 1 ≤ s := i.isLt
      unfold wOf KOf at this
      omega
    · simp only [val_bind, getL_val, get2_val, mulQ_val]
      exact H.dom ((H.hw l).mul (H.hK i l)) H.d3 H.b3
    · simp only [val_bind, getL_val, get2_val, mulQ_val]
      exact H.dom (wit_suffix s (fun l => wOf wt l * KOf Kt i l) (Nat.mul_pos H.hDw H.hDK)
        (fun l => (H.hw l).mul (H.hK i l)) j) H.d3 H.b4
  have := sum_finRange_le s _ _ this
  simp only [List.length_finRange]
  omega

theorem kappaM_time_le (H : HerdDom s wt Kt Dw Bw DK BK DG Bq Z) :
    (kappaM s wt Kt).time ≤ s * (s * (3 * s + (2 * Z + 1) ^ 2) + s * (2 * Z + 1) ^ 2) + s + 1 := by
  unfold kappaM
  rw [mapL_time]
  have : ∀ j : Fin s, (sumL (fun l : Fin s => do
      let a ← getL wt l 0
      let k ← get2 Kt l j
      mulQ a k) (List.finRange s)).time ≤
        s * (3 * s + (2 * Z + 1) ^ 2) + s * (2 * Z + 1) ^ 2 := by
    intro j
    refine sumL_finRange_time s _ (3 * s + (2 * Z + 1) ^ 2) Z (fun l => ?_) (fun l => ?_)
      (fun i => ?_)
    · simp only [time_bind, getL_time, get2_time, mulQ_time, getL_val, get2_val]
      have := op_le (H.dom (H.hw l) H.d1 H.b1) (H.dom (H.hK l j) H.d2 H.b2)
      have h1 : (l : ℕ) + 1 ≤ s := l.isLt
      have h2 : (j : ℕ) + 1 ≤ s := j.isLt
      unfold wOf KOf at this
      omega
    · simp only [val_bind, getL_val, get2_val, mulQ_val]
      exact H.dom ((H.hw l).mul (H.hK l j)) H.d3 H.b3
    · simp only [val_bind, getL_val, get2_val, mulQ_val]
      exact H.dom (wit_suffix s (fun l => wOf wt l * KOf Kt l j) (Nat.mul_pos H.hDw H.hDK)
        (fun l => (H.hw l).mul (H.hK l j)) i) H.d3 H.b4
  have := sum_finRange_le s _ _ this
  simp only [List.length_finRange]
  omega

theorem tauM_time_le (H : HerdDom s wt Kt Dw Bw DK BK DG Bq Z) :
    (tauM s wt ((List.finRange s).map (rhoV wt Kt))).time ≤
      s * (2 * s + (2 * Z + 1) ^ 2) + s * (2 * Z + 1) ^ 2 := by
  have hrhoW := wit_rhoV H.hw H.hK H.hDw H.hDK
  have hD : Dw * (Dw * DK) ≤ DG := by rw [← H.d4]; exact le_of_eq (by ring)
  unfold tauM
  refine sumL_finRange_time s _ (2 * s + (2 * Z + 1) ^ 2) Z (fun l => ?_) (fun l => ?_)
    (fun j => ?_)
  · simp only [time_bind, getL_time, mulQ_time, getL_val, getD_map_finRange]
    have := op_le (H.dom (H.hw l) H.d1 H.b1) (H.dom (hrhoW l) H.d3 H.b4)
    have h1 : (l : ℕ) + 1 ≤ s := l.isLt
    unfold wOf at this
    omega
  · simp only [val_bind, getL_val, mulQ_val, getD_map_finRange]
    exact H.dom ((H.hw l).mul (hrhoW l)) hD H.b5
  · simp only [val_bind, getL_val, mulQ_val, getD_map_finRange]
    exact H.dom (wit_suffix s (fun l => wOf wt l * rhoV wt Kt l)
      (Nat.mul_pos H.hDw (Nat.mul_pos H.hDw H.hDK)) (fun l => (H.hw l).mul (hrhoW l)) j) hD H.b6

theorem cgramTabM_time_le (H : HerdDom s wt Kt Dw Bw DK BK DG Bq Z) :
    (cgramTabM s Kt ((List.finRange s).map (rhoV wt Kt)) ((List.finRange s).map (kappaV wt Kt))
      (∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l')).time ≤
        s * (s * (4 * s + 3 * (2 * Z + 1) ^ 2) + s + 1) + s + 1 := by
  have hrhoW := wit_rhoV H.hw H.hK H.hDw H.hDK
  have hkapW := wit_kappaV H.hw H.hK H.hDw H.hDK
  have htau := (wit_tau H.hw H.hK H.hDw H.hDK).congr_D H.d4
  have hstau := H.dom htau le_rfl H.b7
  unfold cgramTabM
  rw [mapL_time]
  have : ∀ i : Fin s, (mapL (fun j : Fin s => do
      let k ← get2 Kt i j
      let r ← getL ((List.finRange s).map (rhoV wt Kt)) i 0
      let q ← getL ((List.finRange s).map (kappaV wt Kt)) j 0
      let t₁ ← subQ k r
      let t₂ ← subQ t₁ q
      addQ t₂ (∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l'))
      (List.finRange s)).time ≤ s * (4 * s + 3 * (2 * Z + 1) ^ 2) + s + 1 := by
    intro i
    rw [mapL_time]
    have : ∀ j : Fin s, (do
        let k ← get2 Kt i j
        let r ← getL ((List.finRange s).map (rhoV wt Kt)) i 0
        let q ← getL ((List.finRange s).map (kappaV wt Kt)) j 0
        let t₁ ← subQ k r
        let t₂ ← subQ t₁ q
        addQ t₂ (∑ l : Fin s, ∑ l' : Fin s, wOf wt l * wOf wt l' * KOf Kt l l') :
          TimeM ℚ).time ≤ 4 * s + 3 * (2 * Z + 1) ^ 2 := by
      intro j
      simp only [time_bind, get2_time, getL_time, subQ_time, addQ_time, get2_KOf, getL_val,
        subQ_val, getD_map_finRange]
      have hk' := ((H.hK i j).scale (pow_pos H.hDw 2)).congr_D
        (show DK * Dw ^ 2 = DG by rw [← H.d4]; ring)
      have hr' := ((hrhoW i).scale H.hDw).congr_D (show Dw * DK * Dw = DG by rw [← H.d4]; ring)
      have hq' := ((hkapW j).scale H.hDw).congr_D (show Dw * DK * Dw = DG by rw [← H.d4]; ring)
      have hb8 := H.b8
      have s1 : sizeQ (KOf Kt i j - rhoV wt Kt i) ≤ Z := H.dom (hk'.sub hr') le_rfl (by omega)
      have s2 : sizeQ (KOf Kt i j - rhoV wt Kt i - kappaV wt Kt j) ≤ Z :=
        H.dom ((hk'.sub hr').sub hq') le_rfl (by omega)
      have o1 := op_le (H.dom (H.hK i j) H.d2 H.b2) (H.dom (hrhoW i) H.d3 H.b4)
      have o2 := op_le s1 (H.dom (hkapW j) H.d3 H.b4)
      have o3 := op_le s2 hstau
      have h1 : (i : ℕ) + 1 ≤ s := i.isLt
      have h2 : (j : ℕ) + 1 ≤ s := j.isLt
      omega
    have := sum_finRange_le s _ _ this
    simp only [List.length_finRange]
    omega
  have := sum_finRange_le s _ _ this
  simp only [List.length_finRange]
  omega

/-- The final arithmetic of `herdM_time_le`. -/
theorem herd_total {s M R t₁ t₂ t₃ t₄ t₅ t₆ : ℕ} (hR : 1 ≤ R)
    (h₁ : t₁ ≤ s * (s * (3 * s + R) + s * R) + s + 1)
    (h₂ : t₂ ≤ s * (s * (3 * s + R) + s * R) + s + 1)
    (h₃ : t₃ ≤ s * (2 * s + R) + s * R)
    (h₄ : t₄ ≤ s * (s * (4 * s + 3 * R) + s + 1) + s + 1)
    (h₅ : t₅ ≤ s * (2 * s) + s + 1)
    (h₆ : t₆ ≤ M * (s * s + 3 * s * R + 3 * s + 4) + 1) :
    t₁ + (t₂ + (t₃ + (t₄ + (t₅ + t₆)))) ≤ 40 * (M + 1) * (s + 1) ^ 3 * R := by
  obtain ⟨u, hu⟩ : ∃ u, u = s + 1 := ⟨_, rfl⟩
  rw [← hu]
  have hsu : s ≤ u := by omega
  have hu1 : 1 ≤ u := by omega
  have f0 : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ hu1
  have f1 : u ^ 3 ≤ u ^ 3 * R := Nat.le_mul_of_pos_right _ hR
  have f2 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right hu1 (by omega)
  have f3 : u ≤ u ^ 2 := by nlinarith
  have f4 : u ^ 2 * R ≤ u ^ 3 * R := Nat.mul_le_mul_right _ f2
  have f5 : u * R ≤ u ^ 2 * R := Nat.mul_le_mul_right _ f3
  have g1 : s * (s * (3 * s + R) + s * R) + s + 1 ≤ 7 * u ^ 3 * R := by
    have : s * (s * (3 * s + R) + s * R) + s + 1 ≤ u * (u * (3 * u + R) + u * R) + u + 1 := by
      gcongr
    have e : u * (u * (3 * u + R) + u * R) + u + 1 = 3 * u ^ 3 + 2 * (u ^ 2 * R) + u + 1 := by
      ring
    have e2 : 7 * u ^ 3 * R = 7 * (u ^ 3 * R) := by ring
    omega
  have g2 : s * (2 * s + R) + s * R ≤ 4 * u ^ 3 * R := by
    have : s * (2 * s + R) + s * R ≤ u * (2 * u + R) + u * R := by gcongr
    have e : u * (2 * u + R) + u * R = 2 * u ^ 2 + 2 * (u * R) := by ring
    have e2 : 4 * u ^ 3 * R = 4 * (u ^ 3 * R) := by ring
    omega
  have g3 : s * (s * (4 * s + 3 * R) + s + 1) + s + 1 ≤ 11 * u ^ 3 * R := by
    have : s * (s * (4 * s + 3 * R) + s + 1) + s + 1 ≤ u * (u * (4 * u + 3 * R) + u + 1) + u + 1 :=
      by gcongr
    have e : u * (u * (4 * u + 3 * R) + u + 1) + u + 1 =
        4 * u ^ 3 + 3 * (u ^ 2 * R) + u ^ 2 + 2 * u + 1 := by ring
    have e2 : 11 * u ^ 3 * R = 11 * (u ^ 3 * R) := by ring
    omega
  have g4 : s * (2 * s) + s + 1 ≤ 4 * u ^ 3 * R := by
    have : s * (2 * s) + s + 1 ≤ u * (2 * u) + u + 1 := by gcongr
    have e : u * (2 * u) + u + 1 = 2 * u ^ 2 + u + 1 := by ring
    have e2 : 4 * u ^ 3 * R = 4 * (u ^ 3 * R) := by ring
    omega
  have g5 : s * s + 3 * s * R + 3 * s + 4 ≤ 11 * (u ^ 3 * R) := by
    have : s * s + 3 * s * R + 3 * s + 4 ≤ u * u + 3 * u * R + 3 * u + 4 := by gcongr
    have e : u * u + 3 * u * R + 3 * u + 4 = u ^ 2 + 3 * (u * R) + 3 * u + 4 := by ring
    omega
  have g6 := Nat.mul_le_mul_left M g5
  have e3 : 40 * (M + 1) * u ^ 3 * R = 40 * (M * (u ^ 3 * R)) + 40 * (u ^ 3 * R) := by ring
  have e4 : M * (11 * (u ^ 3 * R)) = 11 * (M * (u ^ 3 * R)) := by ring
  have e5 : 7 * u ^ 3 * R = 7 * (u ^ 3 * R) := by ring
  have e6 : 4 * u ^ 3 * R = 4 * (u ^ 3 * R) := by ring
  have e7 : 11 * u ^ 3 * R = 11 * (u ^ 3 * R) := by ring
  omega

theorem herd_le_Q {a b c P BK : ℕ} (ha : a ≤ P) (hb : b ≤ P) (hc : c ≤ BK + 1) :
    a * b * c ≤ (BK + 1) * P ^ 2 :=
  calc a * b * c ≤ P * P * (BK + 1) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = (BK + 1) * P ^ 2 := by ring

/-- The domination facts for the canonical parameters. -/
theorem herdDom_of (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) (hDw : 0 < Dw) (hDK : 0 < DK) (M : ℕ) :
    HerdDom s wt Kt Dw Bw DK BK (Dw ^ 2 * DK) (herdB s M Dw Bw BK) (herdZ s M Dw Bw DK BK) := by
  obtain ⟨P, hP⟩ : ∃ P, P = herdP s Dw Bw := ⟨_, rfl⟩
  have hPw : Bw ≤ P := by rw [hP, herdP]; nlinarith
  have hPs : s * Bw ≤ P := by rw [hP, herdP]; nlinarith
  have hP1 : Dw + s * Bw ≤ P := by rw [hP, herdP]; nlinarith
  have hPpos : 1 ≤ P := by omega
  have hQ : ∀ {B' : ℕ}, B' ≤ (BK + 1) * P ^ 2 → B' ≤ herdB s M Dw Bw BK := by
    intro B' h
    rw [herdB, ← hP]
    exact h.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hBK : BK ≤ BK + 1 := by omega
  have h1 : 1 ≤ BK + 1 := by omega
  have hDw2 : 1 ≤ Dw ^ 2 := Nat.one_le_pow _ _ hDw
  refine ⟨hw, hK, hDw, hDK, fun hy hD hB => (hy.sizeQ_le_of hD hB).trans le_rfl, ?_, ?_, ?_,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc Dw = Dw * 1 := (mul_one _).symm
      _ ≤ Dw ^ 2 * DK := by
        have : Dw ≤ Dw ^ 2 := by nlinarith
        exact Nat.mul_le_mul this hDK
  · calc DK = 1 * DK := (one_mul _).symm
      _ ≤ Dw ^ 2 * DK := Nat.mul_le_mul_right _ hDw2
  · have : Dw ≤ Dw ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ this
  · exact hQ (by simpa using herd_le_Q hPw hPpos h1)
  · exact hQ (by simpa using herd_le_Q hPpos hPpos hBK)
  · exact hQ (by simpa using herd_le_Q hPw hPpos hBK)
  · exact hQ (le_of_eq_of_le (by ring) (herd_le_Q hPs hPpos hBK))
  · exact hQ (le_of_eq_of_le (by ring) (herd_le_Q hPw hPs hBK))
  · exact hQ (le_of_eq_of_le (by ring) (herd_le_Q hPs hPs hBK))
  · exact hQ (le_of_eq_of_le (by ring) (herd_le_Q hPs hPs hBK))
  · refine hQ (le_trans ?_ (herd_le_Q hP1 hP1 hBK))
    have e : (Dw + s * Bw) * (Dw + s * Bw) * BK =
        BK * Dw ^ 2 + s * (Bw * BK) * Dw + s * (Bw * BK) * Dw + s * s * Bw * Bw * BK := by ring
    omega

/-- **Time of the herd mirror.** -/
theorem herdM_time_le {M : ℕ} (hw : ∀ i : Fin s, Wit (wOf wt i) Dw Bw)
    (hK : ∀ i j : Fin s, Wit (KOf Kt i j) DK BK) :
    (herdM s M wt Kt).time ≤ herdCost s M (herdZ s M Dw Bw DK BK) := by
  by_cases hs : 0 < s
  swap
  · rw [herdM, dif_neg hs, time_charge, herdCost]
    have : 0 < 40 * (M + 1) * (s + 1) ^ 3 * (2 * herdZ s M Dw Bw DK BK + 1) ^ 2 := by positivity
    omega
  have hDw : 0 < Dw := (hw ⟨0, hs⟩).pos
  have hDK : 0 < DK := (hK ⟨0, hs⟩ ⟨0, hs⟩).pos
  have H := herdDom_of hw hK hDw hDK M
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = herdZ s M Dw Bw DK BK := ⟨_, rfl⟩
  rw [← hZ] at H ⊢
  -- the loop
  have hGW := wit_cgram hw hK hDw hDK
  have hBG : (2 * M + 3) * (BK * (Dw + s * Bw) ^ 2) ≤ herdB s M Dw Bw BK := by
    rw [herdB]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (herd_le_Q (P := herdP s Dw Bw)
      (show Dw + s * Bw ≤ herdP s Dw Bw by rw [herdP]; nlinarith)
      (show Dw + s * Bw ≤ herdP s Dw Bw by rw [herdP]; nlinarith) (le_refl (BK + 1))))
    nlinarith
  have hZloop : ∀ {y : ℚ} {B : ℕ}, Wit y (Dw ^ 2 * DK) B →
      B ≤ (2 * M + 3) * (BK * (Dw + s * Bw) ^ 2) → sizeQ y ≤ Z :=
    fun hy hB => H.dom hy le_rfl (hB.trans hBG)
  have h2Z : sizeQ (2 : ℚ) ≤ Z := H.dom (Wit.natCast 2) (by
      have := Nat.mul_le_mul (Nat.one_le_pow 2 Dw hDw) hDK; simpa using this)
    (by rw [herdB]; have : 1 ≤ (BK + 1) * herdP s Dw Bw ^ 2 := Nat.one_le_iff_ne_zero.2 (by
          rw [herdP]; positivity)
        nlinarith)
  have tloop := herdLoopM_time_le (M := M) (cgram (wOf wt) (KOf Kt)) ⟨0, hs⟩ hGW hZloop h2Z
    M 0 (by omega) (fun j => cgram (wOf wt) (KOf Kt) j j) (fun i => by simpa using hGW i i)
  -- the initial scores
  have tsc : (mapL (fun j : Fin s => get2 ((List.finRange s).map fun i => (List.finRange s).map
      fun j => cgram (wOf wt) (KOf Kt) i j) j j) (List.finRange s)).time ≤ s * (2 * s) + s + 1 := by
    rw [mapL_time]
    have := sum_finRange_le s (fun j => (get2 ((List.finRange s).map fun i =>
      (List.finRange s).map fun j => cgram (wOf wt) (KOf Kt) i j) j j).time) (2 * s) fun j => by
        simp only [get2_time]; have := j.isLt; omega
    simp only [List.length_finRange]
    omega
  have hscv : (mapL (fun j : Fin s => get2 ((List.finRange s).map fun i => (List.finRange s).map
      fun j => cgram (wOf wt) (KOf Kt) i j) j j) (List.finRange s)).val =
      (List.finRange s).map fun j => cgram (wOf wt) (KOf Kt) j j := by
    simp only [mapL_val, get2_val, getD_map_finRange]
  rw [herdM, dif_pos hs, herdCost, herdRunM_time_eq]
  simp only [rhoM_val, kappaM_val, tauM_val, cgramTabM_val]
  rw [hscv]
  exact herd_total (Nat.one_le_pow _ _ (by omega)) (rhoM_time_le H) (kappaM_time_le H)
    (tauM_time_le H) (cgramTabM_time_le H) tsc tloop

end RunTime

end CriticalCounting.Walks.Cost
