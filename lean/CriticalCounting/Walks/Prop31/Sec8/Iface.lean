import CriticalCounting.Walks.Prop31.Sec8.Ops
import CriticalCounting.Walks.Prop31.Transport.Back
import CriticalCounting.Walks.Prop31.Transport.Forward

/-!
# Sec8/Iface: cross-lane interfaces consumed by §8, stated as explicit `Prop`s

Lane L8. These are the *consumer forms* (B3 §2) of statements owned by other lanes. Nothing here
is assumed globally: every theorem of this lane that uses one of them takes it as an explicit
hypothesis, to be discharged at assembly.

* `PertHyp w C γ R` — the (eq:pert) clauses of one row (the output of the **analytic
  observation**, L7 S7.2/S7.4, applied to a specific row formula; same-sign lifts by one common
  similarity, as in `LiftSys`). Exactly the `pert1`/`pert2` fields of L4's `RowHyp`.
* Lemma 7.1 is **not** a hypothesis: it is imported from lane L4 (`Transport.back`,
  `Transport.forward`, proved). `back'`/`forward'` repackage the smallness condition
  `n ≤ 2^K`, `(K+1)² γ² (3·10⁷ C⁷) ≤ c³` as `T71Small n C c γ`.
* `TrialSub Λ Y β` — the subtree form of **(eq:trial)** (B3 S8.6 sum form): for every sign, every
  node `q`, every depth `n` and every `u`, the full-tree sum from `q` of `‖(Ỹ_p - Y_p)u‖²` with
  relative weights `d^{-(|p|-|q|)}` is `≤ β² ‖u‖²`. (Discharged at assembly from I-Trial at the
  start `v_q` with prior `D' ∪ E_q` and the subtree embedding S8.0; off the prefix tree the angle
  symbol is `0`, so its lift error is `0`.) The same form with `Y = J` is the **(eq:J)**-plus-
  expected-visits bound (I-J, §1.2): `E_q Σ_p ‖(J̃_{v_p} - J_{v_p})u‖² ≤ C²α² b(s̄) ‖u‖²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The (eq:pert) clauses of a row (analytic-observation output). -/
structure PertHyp (w : ι → ℝ) (C γ : ℝ) (R : Row d ι) : Prop where
  pert1 : ∀ i u, nrm w (R.A i u) + nrm w (R.As i u) ≤ C * (R.D u + γ * nrm w (dg R.B u))
  pert2 : ∀ z u, ‖ip w z (R.Abar u)‖ ≤ C * (R.D z * R.D u + nrm w (dg R.B z) * R.D u +
    R.D z * nrm w (dg R.B u) + γ * nrm w (dg R.B z) * nrm w (dg R.B u))

/-- Smallness of Lemma 7.1 for depth `n` (L4's `back`/`forward`: `n ≤ 2^K`,
`(K+1)² γ² (3·10⁷ C⁷) ≤ c³`). -/
def T71Small (n : ℕ) (C c γ : ℝ) : Prop :=
  ∃ K : ℕ, n ≤ 2 ^ K ∧ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3

/-- Lemma 7.1 (eq:back), L4's `Transport.back`, with the smallness packaged as `T71Small`. -/
theorem back' [NeZero d] {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
    {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ} (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C)
    (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hs : T71Small n C c γ) :
    nsq w (Z v) + tS stop (SpN w R Z) v n ≤ 32 * C / c * tE stop (fun y => nsq w (Z y)) v n := by
  obtain ⟨K, hK, hsm⟩ := hs
  exact back h hC hc hc1 hγ0 hK hsm

/-- Lemma 7.1 forward corollary, L4's `Transport.forward`, with `T71Small`. -/
theorem forward' [NeZero d] {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool}
    {R : Word d → Row d ι} {v : Word d} {n : ℕ} (h : RHyp w C c γ stop R v n) (hC : 1 ≤ C)
    (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hs : T71Small n C c γ) {X : Word d → ι → ℂ}
    (hX : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
      X (v ++ x ++ [i]) = (R (v ++ x)).opS i (X (v ++ x))) :
    tE stop (fun y => nsq w (X y)) v n ≤ 32 * C / c * nsq w (X v) := by
  obtain ⟨K, hK, hsm⟩ := hs
  exact forward h hC hc hc1 hγ0 hK hsm hX

/-- **Interface (eq:trial), subtree form** (and (eq:J) with expected visits, for `Y = J`). -/
def TrialSub {w : ι → ℝ} (Λ : LiftSys ι w) (Y : Word d → ι → ℝ) (β : ℝ) : Prop :=
  ∀ (σ : Bool) (q : Word d) (n : ℕ) (u : ι → ℂ),
    tS (fun _ => false) (fun p => nsq w (Λ.err σ (Y p) u)) q n ≤ β ^ 2 * nsq w u

/-- `PertHyp` is monotone in the constant. -/
lemma PertHyp.mono {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {C C' γ : ℝ} {R : Row d ι}
    (h : PertHyp w C γ R) (hCC : C ≤ C') (hγ : 0 ≤ γ) : PertHyp w C' γ R where
  pert1 i u := (h.pert1 i u).trans (mul_le_mul_of_nonneg_right hCC
    (add_nonneg (apply_nonneg _ _) (mul_nonneg hγ (nrm_nonneg _))))
  pert2 z u := (h.pert2 z u).trans (mul_le_mul_of_nonneg_right hCC (by
    have := apply_nonneg R.D z; have := apply_nonneg R.D u
    have := nrm_nonneg (w := w) (dg R.B z); have := nrm_nonneg (w := w) (dg R.B u)
    positivity))

/-- Operator-norm closeness from the subtree form (its root term). -/
lemma TrialSub.nrm_le {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} {Y : Word d → ι → ℝ}
    {β : ℝ} (hβ : 0 ≤ β) (h : TrialSub Λ Y β) (σ : Bool) (q : Word d) (u : ι → ℂ) :
    nrm w (Λ.err σ (Y q) u) ≤ β * nrm w u := by
  have h1 := h σ q 1 u
  simp only [tS_succ, if_false, Bool.false_eq_true] at h1
  simp only [tS, sum_const_zero, zero_div, add_zero] at h1
  have h2 : nrm w (Λ.err σ (Y q) u) ^ 2 ≤ (β * nrm w u) ^ 2 := by
    rw [nrm_sq hw, mul_pow, nrm_sq hw]; exact h1
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (mul_nonneg hβ (nrm_nonneg _)) two_ne_zero).mp h2

/-! ### Child sums -/

/-- `E Σ_{rows} g(child) ≤ d · (full-tree sum)`: for `g ≥ 0`,
`tS stop (y ↦ (Σ_j g(y·j))/d) q n + g q ≤ tS ⊥ g q (n+1)`. -/
lemma tS_avg_child_add_le (stop : Word d → Bool) {g : Word d → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∀ (n : ℕ) (q : Word d),
      tS stop (fun y => (∑ j, g (y ++ [j])) / d) q n + g q ≤ tS (fun _ => false) g q (n + 1) := by
  intro n
  induction n with
  | zero => intro q; simp [tS]
  | succ n ih =>
    intro q
    rw [tS_succ (fun _ => false), if_neg (by simp)]
    by_cases hs : stop q = true
    · rw [tS_of_stop stop hs, zero_add]
      have : 0 ≤ (∑ i, tS (fun _ => false) g (q ++ [i]) (n + 1)) / d :=
        div_nonneg (sum_nonneg fun i _ => tS_nonneg' _ hg _ _) (Nat.cast_nonneg _)
      linarith
    · rw [tS_succ_of_not stop _ (by simpa using hs)]
      have h : ∀ i, tS stop (fun y => (∑ j, g (y ++ [j])) / d) (q ++ [i]) n + g (q ++ [i]) ≤
          tS (fun _ => false) g (q ++ [i]) (n + 1) := fun i => ih (q ++ [i])
      have hs' := sum_le_sum fun i (_ : i ∈ univ) => h i
      rw [sum_add_distrib] at hs'
      have hd := div_le_div_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) d)
      rw [add_div] at hd
      linarith

/-- A single child term: `tS stop (y ↦ g(y·i)) q n ≤ d · tS ⊥ g q (n+1)`. -/
lemma tS_child_le (hd : 2 ≤ d) (stop : Word d → Bool) {g : Word d → ℝ} (hg : ∀ y, 0 ≤ g y)
    (i : Fin d) (q : Word d) (n : ℕ) :
    tS stop (fun y => g (y ++ [i])) q n ≤ d * tS (fun _ => false) g q (n + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : tS stop (fun y => g (y ++ [i])) q n ≤
      tS stop (fun y => d * ((∑ j, g (y ++ [j])) / d)) q n := by
    refine tS_mono stop fun x _ _ => ?_
    rw [mul_div_cancel₀ _ hd0.ne']
    exact single_le_sum (f := fun j => g (q ++ x ++ [j])) (fun _ _ => hg _) (mem_univ i)
  rw [tS_mul_left] at h1
  have h2 := tS_avg_child_add_le stop hg n q
  have := hg q
  nlinarith

end CriticalCounting.Walks.Prop31.Sec8
