import CriticalCounting.Walks.Prop31.Transport.Tree
import CriticalCounting.Walks.Prop31.Transport.Local
import CriticalCounting.Walks.Prop31.Transport.Seq
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Transport/Cond: the hypotheses of Lemma 7.1 on a tree, (eq:car), the variation functional

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7):

> `E ∑_j D_j(u)² ≤ γ² ‖u‖²` from every subtree root for every fixed `u`.            (eq:car)
> Let `Z = E_i (K_i + A_i) Z_i` at each nonterminal row, with terminal vector `Z_σ`. …
> Let `𝒱(X)` be the supremum over deterministic time partitions of the expected sum of squared
> increments of an adapted vector `X`. Write `J(X) = E ∑_j D_j(X_j)²`.

* `THyp w C c γ stop R Z v n`: rows `R y`, process `Z`, the recursion (`recur`), (eq:row)+(eq:pert)
  (`row`) at every nonstopped node `v ++ x`, `|x| < n`, and (eq:car) at every subtree root
  `v ++ x`, `|x| ≤ n` (`car`).  `THyp.sub` re-roots; `THyp.mono` enlarges the stop predicate.
* `carCond` (conditional Carleson): a vector fixed at time `s` has
  `E ∑_{j ∈ T} D_j(U_s)² ≤ γ² E‖U_s‖²` for any set `T` of times in `[s, n)`.
* Time-indexed processes `X : ℕ → Word d → ℋ` are evaluated along a path as `X j (cut v j ω)`
  (adapted by construction).  `Vsum` is the partition sum, `Vsup` its supremum over full
  partitions `Part n` (monotone `π` with `π 0 = 0`, `π n = n`), `Jf` the functional `J`.

Deviation: a time partition is a monotone map with exactly `n` (possibly degenerate) steps;
this is the same supremum as over all deterministic partitions of `[0, n]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The row hypotheses (eq:row), (eq:pert) and (eq:car) on the stopped tree `(stop, v, n)`
(everything except the recursion). -/
structure RHyp (w : ι → ℝ) (C c γ : ℝ) (stop : Word d → Bool) (R : Word d → Row d ι)
    (v : Word d) (n : ℕ) : Prop where
  w_nonneg : ∀ x, 0 ≤ w x
  row : ∀ x : Word d, x.length < n → stop (v ++ x) = false → RowHyp w C c γ (R (v ++ x))
  car : ∀ x : Word d, x.length ≤ n → ∀ u : ι → ℂ,
    tS stop (fun y => (R y).D u ^ 2) (v ++ x) (n - x.length) ≤ γ ^ 2 * nsq w u

/-- Hypotheses of Lemma 7.1 on the stopped tree `(stop, v, n)`: `RHyp` and the backward
recursion `Z = E_i (K_i + A_i) Z_i` at every row. -/
structure THyp (w : ι → ℝ) (C c γ : ℝ) (stop : Word d → Bool) (R : Word d → Row d ι)
    (Z : Word d → ι → ℂ) (v : Word d) (n : ℕ) : Prop extends RHyp w C c γ stop R v n where
  recur : ∀ x : Word d, x.length < n → stop (v ++ x) = false →
    Z (v ++ x) = vavg fun i => (R (v ++ x)).op i (Z (v ++ x ++ [i]))

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

/-- Re-rooting at a descendant. -/
lemma THyp.sub (h : THyp w C c γ stop R Z v n) (x₀ : Word d) (hx : x₀.length ≤ n) :
    THyp w C c γ stop R Z (v ++ x₀) (n - x₀.length) where
  w_nonneg := h.w_nonneg
  recur x hx' hs := by
    have := h.recur (x₀ ++ x) (by simp; omega) (by simpa using hs)
    simpa using this
  row x hx' hs := by
    have := h.row (x₀ ++ x) (by simp; omega) (by simpa using hs)
    simpa using this
  car x hx' u := by
    have := h.car (x₀ ++ x) (by simp; omega) u
    simp only [List.length_append] at this
    rw [show n - (x₀.length + x.length) = n - x₀.length - x.length by omega] at this
    rwa [List.append_assoc]

/-- Enlarging the stop predicate. -/
lemma THyp.mono (h : THyp w C c γ stop R Z v n) {stop' : Word d → Bool}
    (hst : ∀ y, stop y = true → stop' y = true) : THyp w C c γ stop' R Z v n where
  w_nonneg := h.w_nonneg
  recur x hx hs := h.recur x hx (by
    cases hh : stop (v ++ x)
    · rfl
    · rw [hst _ hh] at hs; exact absurd hs (by simp))
  row x hx hs := h.row x hx (by
    cases hh : stop (v ++ x)
    · rfl
    · rw [hst _ hh] at hs; exact absurd hs (by simp))
  car x hx u := (tS_le_of_le_stop stop hst (fun y => sq_nonneg _) _ _).trans (h.car x hx u)

/-- (F5): `D(u) ≤ γ ‖u‖` at every row. -/
lemma THyp.D_le (h : THyp w C c γ stop R Z v n) (hγ : 0 ≤ γ)
    {x : Word d} (hx : x.length < n) (hs : stop (v ++ x) = false) (u : ι → ℂ) :
    (R (v ++ x)).D u ≤ γ * nrm w u := by
  have h1 := tS_le_of_row stop (f := fun y => (R y).D u ^ 2) (fun y => sq_nonneg _) hs
    (show 0 < n - x.length by omega)
  have h2 := (h.car x hx.le u)
  have h3 : (R (v ++ x)).D u ^ 2 ≤ (γ * nrm w u) ^ 2 := by
    rw [mul_pow, nrm_sq h.w_nonneg]; exact h1.trans h2
  exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (mul_nonneg hγ (nrm_nonneg _)) two_ne_zero).mp h3

/-! ### Cuts -/

lemma cut_cut (v : Word d) {i j : ℕ} (hij : i ≤ j) (ω : Word d) :
    cut v i (cut v j ω) = cut v i ω := by
  simp only [cut, List.take_take]; congr 1; omega

lemma cut_reindex {v y : Word d} {s : ℕ} (hy : y.length = v.length + s) (i : ℕ) (ω : Word d) :
    cut v (s + i) ω = cut y i ω := by
  simp only [cut]; congr 1; omega

lemma cut_ext {v y : Word d} {s : ℕ} (hy : y.length = v.length + s) (x : Word d) :
    cut v s (y ++ x) = y := by
  simp only [cut]; rw [← hy, List.take_left']; rfl

lemma cut_stopped {v x : Word d} {s j : ℕ} (hx : x.length ≤ s) (hj : s ≤ j) :
    cut v j (v ++ x) = v ++ x := by
  simp only [cut]; rw [List.take_of_length_le (by simp; omega)]

/-! ### Conditional Carleson -/

variable [NeZero d]

lemma rowPart_nonneg {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Word d) : 0 ≤ rowPart stop f y := by
  unfold rowPart; split_ifs; exacts [le_rfl, hf y]

/-- **Conditional Carleson.** A vector fixed at time `s` obeys (eq:car) in expectation. -/
lemma carCond (h : THyp w C c γ stop R Z v n) {s : ℕ} (hs : s ≤ n) (T : Finset ℕ)
    (hT : ∀ j ∈ T, s ≤ j ∧ j < n) (U : Word d → ι → ℂ) :
    tE stop (fun ω => ∑ j ∈ T, rowPart stop (fun y => (R y).D (U (cut v s ω)) ^ 2) (cut v j ω)) v n
      ≤ γ ^ 2 * tE stop (fun ω => nsq w (U (cut v s ω))) v n := by
  set F : Word d → ℝ := fun ω =>
    ∑ j ∈ Ico s n, rowPart stop (fun y => (R y).D (U (cut v s ω)) ^ 2) (cut v j ω)
  have step1 : tE stop (fun ω => ∑ j ∈ T, rowPart stop
      (fun y => (R y).D (U (cut v s ω)) ^ 2) (cut v j ω)) v n ≤ tE stop F v n := by
    refine tE_mono stop fun x _ _ => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
      rowPart_nonneg (fun y => sq_nonneg _) _
    rw [mem_Ico]; exact hT j hj
  refine step1.trans ?_
  rw [tE_tower stop F hs v, tE_cut stop (fun y => nsq w (U y)) hs v, ← tE_mul_left]
  refine tE_mono stop fun x hx ht => ?_
  by_cases hst : stop (v ++ x) = true
  · rw [tE_of_stop stop hst]
    have : F (v ++ x) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [mem_Ico] at hj
      rw [cut_stopped hx hj.1]; simp [rowPart, hst]
    rw [this]; exact mul_nonneg (sq_nonneg _) (nsq_nonneg h.w_nonneg _)
  · have hxs : x.length = s := by
      rcases ht with ht | ht
      · exact ht
      · exact absurd ht hst
    have hy : (v ++ x).length = v.length + s := by simp [hxs]
    have hF : tE stop F (v ++ x) (n - s) =
        tS stop (fun y => (R y).D (U (v ++ x)) ^ 2) (v ++ x) (n - s) := by
      rw [tS_eq_tE]
      refine tE_congr stop fun x' _ _ => ?_
      simp only [F]
      rw [cut_ext hy x', sum_Ico_eq_sum_range]
      exact sum_congr rfl fun i _ => by rw [cut_reindex hy]
    rw [hF]
    have := h.car x (by omega) (U (v ++ x))
    rwa [hxs] at this

/-! ### Partitions, the variation functional, `J` -/

/-- Full partitions of `[0, n]`: monotone `π` with `π 0 = 0`, `π n = n` (`n` steps, possibly
degenerate). -/
def Part (n : ℕ) : Type := {π : ℕ → ℕ // Monotone π ∧ π 0 = 0 ∧ π n = n}

instance (n : ℕ) : Nonempty (Part n) := ⟨⟨id, monotone_id, rfl, rfl⟩⟩

lemma Part.le_n (π : Part n) {l : ℕ} (hl : l ≤ n) : π.1 l ≤ n := by
  have := π.2.1 hl; rwa [π.2.2.2] at this

/-- The value at time `j` of a time-indexed process along the path `ω`. -/
def pv (v : Word d) (X : ℕ → Word d → ι → ℂ) (j : ℕ) (ω : Word d) : ι → ℂ := X j (cut v j ω)

/-- The partition sum `∑_l E‖X_{π(l+1)} − X_{π l}‖²`. -/
def Vsum (w : ι → ℝ) (stop : Word d → Bool) (v : Word d) (n : ℕ) (X : ℕ → Word d → ι → ℂ)
    (π : ℕ → ℕ) : ℝ :=
  ∑ l ∈ range n, tE stop (fun ω => nsq w (pv v X (π (l + 1)) ω - pv v X (π l) ω)) v n

/-- The variation functional `𝒱(X)`: supremum of `Vsum` over full partitions. -/
def Vsup (w : ι → ℝ) (stop : Word d → Bool) (v : Word d) (n : ℕ) (X : ℕ → Word d → ι → ℂ) : ℝ :=
  ⨆ π : Part n, Vsum w stop v n X π.1

/-- `J(X) = E ∑_{j<σ} D_j(X_j)²`. -/
def Jf (stop : Word d → Bool) (R : Word d → Row d ι) (v : Word d) (n : ℕ)
    (X : ℕ → Word d → ι → ℂ) : ℝ :=
  tE stop (fun ω => ∑ j ∈ range n, rowPart stop (fun y => (R y).D (X j y) ^ 2) (cut v j ω)) v n

lemma Vsum_nonneg (hw : ∀ x, 0 ≤ w x) (X : ℕ → Word d → ι → ℂ) (π : ℕ → ℕ) :
    0 ≤ Vsum w stop v n X π :=
  sum_nonneg fun l _ => tE_nonneg' stop (fun ω => nsq_nonneg hw _) v n

lemma Vsum_le_crude (hw : ∀ x, 0 ≤ w x) (X : ℕ → Word d → ι → ℂ) (π : Part n) :
    Vsum w stop v n X π.1 ≤
      ∑ _l ∈ range n, tE stop (fun ω => 4 * ∑ t ∈ range (n + 1), nsq w (pv v X t ω)) v n := by
  refine sum_le_sum fun l hl => tE_mono stop fun x _ _ => ?_
  rw [mem_range] at hl
  have h1 := nsq_sub_le hw (pv v X (π.1 (l + 1)) (v ++ x)) (pv v X (π.1 l) (v ++ x))
  have hle : ∀ t, t ≤ n → nsq w (pv v X t (v ++ x)) ≤ ∑ t ∈ range (n + 1), nsq w (pv v X t (v ++ x)) :=
    fun t ht => single_le_sum (f := fun t => nsq w (pv v X t (v ++ x)))
      (fun t _ => nsq_nonneg hw _) (mem_range.mpr (show t < n + 1 by omega))
  have h2 := hle _ (π.le_n (l := l + 1) (by omega))
  have h3 := hle _ (π.le_n (l := l) (by omega))
  linarith

lemma Vsup_bdd (hw : ∀ x, 0 ≤ w x) (X : ℕ → Word d → ι → ℂ) :
    BddAbove (Set.range fun π : Part n => Vsum w stop v n X π.1) :=
  ⟨_, by rintro _ ⟨π, rfl⟩; exact Vsum_le_crude hw X π⟩

lemma le_Vsup (hw : ∀ x, 0 ≤ w x) (X : ℕ → Word d → ι → ℂ) (π : Part n) :
    Vsum w stop v n X π.1 ≤ Vsup w stop v n X :=
  le_ciSup (Vsup_bdd hw X) π

lemma Vsup_le {X : ℕ → Word d → ι → ℂ} {M : ℝ} (hM : ∀ π : Part n, Vsum w stop v n X π.1 ≤ M) :
    Vsup w stop v n X ≤ M :=
  ciSup_le hM

lemma Vsup_nonneg (hw : ∀ x, 0 ≤ w x) (X : ℕ → Word d → ι → ℂ) : 0 ≤ Vsup w stop v n X :=
  (Vsum_nonneg hw X _).trans (le_Vsup hw X (Classical.arbitrary _))

end CriticalCounting.Walks.Prop31.Transport
