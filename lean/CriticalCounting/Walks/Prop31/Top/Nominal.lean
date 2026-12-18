import CriticalCounting.Walks.HardCore.Prop31
import CriticalCounting.Walks.Prop31.Top.Markov

/-!
# Walks/Prop31/Top/Nominal: the nominal dart chain and the readout as a function of darts

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3,
"Histories", and §4, "The projections" (`paper/critical-counting-walks.tex`, l. 212, 377):

> The nominal chain chooses a uniform nonreverse slot, ignoring earlier deletions. A missing slot
> goes to a dummy. A history is live until a missing or erased arrival.

> Extend the readout by zero on dead paths.

## Formalization

* `nstep P z k`: one nominal move from the dart `z` through nonreverse slot `k`
  (`Sample.nom`), the dummy `none` for a missing slot; the dummy is absorbing.
* `ndart P st w j`: the nominal dart after `min j t` letters of `w` (positions beyond `t` repeat
  the terminal dart).  `nomChain P st t`: the nominal chain as a letter-driven process
  (`Driven`), with the Markov property `ndart_step`.
* `ndart_eq_dart`: on live words the nominal darts are the darts `Hist.dart` of the run.
* `eq_of_ndart` (`PortInj`): a word whose nominal darts avoid the dummy is determined by them.
* `rd P st t f`: the readout `f(y)` on live words, extended by zero on dead words;
  `rd_dep`: it is a function of the nominal darts at positions `0, …, t`;
  `norm_rd_le`: `‖rd‖ ≤ 1` when `|f| ≤ 1` on a set containing the box.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- One nominal move; `none` is the dummy (missing slot), which is absorbing. -/
def nstep : Option (Dart V d) → Fin d → Option (Dart V d)
  | none, _ => none
  | some a, k => Sample.nom P a k

/-- The nominal dart after `min j t` letters. -/
def ndart {t : ℕ} (w : Word d t) : ℕ → Option (Dart V d)
  | 0 => some (st.x, st.inc)
  | j + 1 => if h : j < t then nstep P (ndart w j) (w ⟨j, h⟩) else ndart w j

variable {t : ℕ}

lemma ndart_zero (w : Word d t) : ndart P st w 0 = some (st.x, st.inc) := rfl

lemma ndart_succ (w : Word d t) (j : ℕ) (h : j < t) :
    ndart P st w (j + 1) = nstep P (ndart P st w j) (w ⟨j, h⟩) := by
  simp only [ndart, dif_pos h]

lemma ndart_succ_of_ge (w : Word d t) (j : ℕ) (h : t ≤ j) :
    ndart P st w (j + 1) = ndart P st w j := by
  simp only [ndart, dif_neg (not_lt.2 h)]

/-- The Markov property of the nominal chain. -/
lemma ndart_step (i : ℕ) : ∀ j, i ≤ j → ∀ (w v : Word d t), ndart P st w i = ndart P st v i →
    (∀ k : Fin t, i ≤ k.val → k.val < j → w k = v k) → ndart P st w j = ndart P st v j := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro w v h _; exact h
  | succ j hij ih =>
    intro w v h hw
    have hj' := ih w v h fun k h1 h2 => hw k h1 (by omega)
    by_cases hj : j < t
    · rw [ndart_succ P st w j hj, ndart_succ P st v j hj, hj',
        hw ⟨j, hj⟩ hij (Nat.lt_succ_self j)]
    · rw [ndart_succ_of_ge P st w j (not_lt.1 hj), ndart_succ_of_ge P st v j (not_lt.1 hj), hj']

variable (t) in
/-- The nominal dart chain as a letter-driven process. -/
def nomChain : Driven (Fin d) (Option (Dart V d)) t where
  X w j := ndart P st w j
  start _ _ := rfl
  step i j w v hij h hw := ndart_step P st i j hij w v h hw

lemma nomChain_X (w : Word d t) (j : ℕ) : (nomChain P st t).X w j = ndart P st w j := rfl

/-- The dummy is absorbing. -/
lemma ndart_none_mono (w : Word d t) {i : ℕ} (h : ndart P st w i = none) :
    ∀ j, i ≤ j → ndart P st w j = none := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases hj : j < t
    · rw [ndart_succ P st w j hj, ih]; rfl
    · rw [ndart_succ_of_ge P st w j (not_lt.1 hj), ih]

lemma init_pre (w : Word d t) (j : ℕ) (hj : j + 1 ≤ t) :
    Fin.init (pre w (j + 1) hj) = pre w j (by omega) := by
  funext k
  simp only [Fin.init, pre]
  congr 1

lemma pre_last (w : Word d t) (j : ℕ) (hj : j + 1 ≤ t) :
    pre w (j + 1) hj (Fin.last j) = w ⟨j, by omega⟩ := by
  simp only [pre]
  congr 1

/-- On live words the nominal darts are the darts of the run. -/
lemma ndart_eq_run (w : Word d t) (hw : (P.runF st t w).isSome) :
    ∀ (j : ℕ) (hj : j ≤ t),
      ndart P st w j = (P.runF st j (pre w j hj)).map fun s => (s.x, s.inc) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hlive := Hist.isSome_pre P st w (j + 1) hj hw
    have erun : P.runF st (j + 1) (pre w (j + 1) hj)
        = (P.runF st j (pre w j (by omega))).bind
            fun s' => P.child s' (w ⟨j, by omega⟩) := by
      simp only [PortNumbering.runF]
      rw [init_pre, pre_last]
    rw [ndart_succ P st w j (by omega), ih (by omega)]
    rw [erun] at hlive ⊢
    rcases h0 : P.runF st j (pre w j (by omega)) with _ | s₀
    · rw [h0] at hlive; simp at hlive
    · rw [h0] at hlive
      simp only [Option.bind_some] at hlive ⊢
      obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.1 hlive
      rw [hs₁, Option.map_some, Option.map_some]
      exact Sample.child_eq_some_nom P hs₁

lemma ndart_eq_dart (w : Word d t) (hw : (P.runF st t w).isSome) (j : Fin (t + 1)) :
    ndart P st w j = Hist.dart P st w j :=
  ndart_eq_run P st w hw j _

lemma ndart_ne_none (w : Word d t) (hw : (P.runF st t w).isSome) {j : ℕ} (hj : j ≤ t) :
    ndart P st w j ≠ none := by
  rw [ndart_eq_run P st w hw j hj]
  simpa [Option.map_eq_none_iff] using (Option.isSome_iff_ne_none.1
    (Hist.isSome_pre P st w j hj hw))

/-- With injective ports, a word whose nominal darts avoid the dummy is determined by them. -/
lemma eq_of_ndart (hP : PortInj P) {w v : Word d t} (hne : ndart P st w t ≠ none)
    (hwv : ∀ j ≤ t, ndart P st w j = ndart P st v j) : w = v := by
  funext k
  have hk : (k : ℕ) < t := k.isLt
  have e := hwv (k + 1) hk
  rw [ndart_succ P st w k hk, ndart_succ P st v k hk, ← hwv k hk.le] at e
  have hne' : ndart P st w (k + 1) ≠ none := fun h =>
    hne (ndart_none_mono P st w h t hk)
  rw [ndart_succ P st w k hk] at hne'
  simp only [Fin.eta] at e hne'
  rcases hz : ndart P st w k with _ | a
  · rw [hz] at hne'; exact absurd rfl hne'
  · rw [hz] at e hne'
    simp only [nstep, Sample.nom] at e hne'
    rcases h1 : P.nbr a.1 (a.2.succAbove (w k)) with _ | u
    · rw [h1] at hne'; exact absurd rfl hne'
    · rcases h2 : P.nbr a.1 (a.2.succAbove (v k)) with _ | u'
      · rw [h1, h2] at e; simp at e
      · rw [h1, h2] at e
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1] at h2
        exact (Fin.succAbove_right_inj).1 (hP _ _ _ _ h1 h2)

/-! ### The readout -/

variable (t) in
/-- The readout `f(y)` on live words, extended by zero on dead words. -/
def rd (f : (Fin d → ℂ) → ℂ) (w : Word d t) : ℂ :=
  if (P.runF st t w).isSome then f (ofRealVec (childAngles P st t w)) else 0

/-- The readout is a function of the nominal darts at the positions `0, …, t`. -/
theorem rd_dep (hP : PortInj P) (f : (Fin d → ℂ) → ℂ) :
    (nomChain P st t).DepOn (Set.Iic t) (rd P st t f) := by
  intro w v hwv
  by_cases hw : (P.runF st t w).isSome
  · rw [eq_of_ndart P st hP (ndart_ne_none P st w hw le_rfl) fun j hj => hwv j hj]
  · by_cases hv : (P.runF st t v).isSome
    · rw [eq_of_ndart P st hP (ndart_ne_none P st v hv le_rfl) fun j hj => (hwv j hj).symm]
    · simp only [rd, hw, hv, Bool.false_eq_true, if_false]

lemma norm_rd_le (hd : 2 ≤ d) (hs : P.Good st) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) {f : (Fin d → ℂ) → ℂ} (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    (w : Word d t) : ‖rd P st t f w‖ ≤ 1 := by
  unfold rd
  split_ifs
  · exact hf1 _ (hU _ (childAngles_mem_realBox P st hd hs w))
  · simp

lemma rd_of_live (f : (Fin d → ℂ) → ℂ) {w : Word d t} (hw : (P.runF st t w).isSome) :
    rd P st t f w = f (ofRealVec (childAngles P st t w)) := by
  simp only [rd, hw, if_true]

end CriticalCounting.Walks.Prop31.Top
