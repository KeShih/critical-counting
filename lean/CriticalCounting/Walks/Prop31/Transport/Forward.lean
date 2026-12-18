import CriticalCounting.Walks.Prop31.Transport.Back

/-!
# Transport/Forward: the forward corollary of Lemma 7.1

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, Lemma 7.1):

> In particular forward products of the adjoints have terminal mean square at most `C'‖u‖²` on
> input `u`. … Take the Hilbert adjoint from the root to the terminal `L²` space for the forward
> assertion.

`forward`: on a stopped tree satisfying `RHyp` (rows (eq:row), (eq:pert), (eq:car)), a process
`X` with `X(y·i) = (K_i + A_i)^* X(y)` at every row satisfies `E‖X_σ‖² ≤ (32C/c) ‖X(v)‖²`.

Proof: `Zrec` solves the backward recursion with terminal data `X` (`RHyp.toTHyp_Zrec`);
`duality` gives `Re⟪X(v), Z(v)⟫ = E Re⟪X_σ, Z_σ⟫ = E‖X_σ‖²`; then Cauchy–Schwarz and `back`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

/-- The backward recursion `Z = E_i (K_i + A_i) Z_i` with terminal data `g` and fuel `m`. -/
def Zrec (stop : Word d → Bool) (R : Word d → Row d ι) (g : Word d → ι → ℂ) :
    Word d → ℕ → ι → ℂ
  | y, 0 => g y
  | y, m + 1 => if stop y then g y else vavg fun i => (R y).op i (Zrec stop R g (y ++ [i]) m)

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {v : Word d} {n : ℕ}

lemma Zrec_of_stop (g : Word d → ι → ℂ) {y : Word d} (hs : stop y = true) (m : ℕ) :
    Zrec stop R g y m = g y := by
  cases m <;> simp [Zrec, hs]

/-- The backward recursion with terminal data satisfies the hypotheses of Lemma 7.1. -/
lemma RHyp.toTHyp_Zrec (h : RHyp w C c γ stop R v n) (g : Word d → ι → ℂ) :
    THyp w C c γ stop R (fun y => Zrec stop R g y (n + v.length - y.length)) v n where
  toRHyp := h
  recur x hx hs := by
    have e1 : n + v.length - (v ++ x).length = (n - x.length - 1) + 1 := by simp; omega
    have e2 : ∀ i : Fin d, n + v.length - (v ++ x ++ [i]).length = n - x.length - 1 := by
      intro i; simp; omega
    simp only [e1, e2, Zrec, hs, if_false, Bool.false_eq_true]

/-- The adjoint relation for the full row operator. -/
lemma RowHyp.ip_op {y : Word d} (hr : RowHyp w C c γ (R y)) (i : Fin d) (p u : ι → ℂ) :
    ip w p ((R y).op i u) = ip w ((R y).opS i p) u := by
  simp only [Row.op, Row.opS, ip_add_right, ip_add_left, ← ip_dg_left, hr.ip_A_right]

/-- **Duality** between a forward process and a backward solution. -/
lemma duality {X Y : Word d → ι → ℂ} (n : ℕ) (v : Word d)
    (hadj : ∀ x : Word d, x.length < n → stop (v ++ x) = false → RowHyp w C c γ (R (v ++ x)))
    (hX : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
      X (v ++ x ++ [i]) = (R (v ++ x)).opS i (X (v ++ x)))
    (hY : ∀ x : Word d, x.length < n → stop (v ++ x) = false →
      Y (v ++ x) = vavg fun i => (R (v ++ x)).op i (Y (v ++ x ++ [i]))) :
    (ip w (X v) (Y v)).re = tE stop (fun y => (ip w (X y) (Y y)).re) v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    by_cases hs : stop v = true
    · rw [tE_of_stop stop hs]
    · have hsf : stop v = false := by simpa using hs
      rw [tE_succ_of_not stop _ hsf]
      have hY0 := hY [] (by simp) (by simpa using hsf)
      have hr := hadj [] (by simp) (by simpa using hsf)
      simp only [List.append_nil] at hY0 hr
      rw [hY0, re_ip_vavg_right]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have hXi := hX [] (by simp) (by simpa using hsf) i
      simp only [List.append_nil] at hXi
      rw [hr.ip_op, ← hXi]
      refine ih (v ++ [i]) (fun x hx hs' => ?_) (fun x hx hs' => ?_) (fun x hx hs' => ?_)
      · have := hadj ([i] ++ x) (by simp; omega) (by simpa using hs'); simpa using this
      · intro j
        have := hX ([i] ++ x) (by simp; omega) (by simpa using hs') j; simpa using this
      · have := hY ([i] ++ x) (by simp; omega) (by simpa using hs'); simpa using this

/-- **Lemma 7.1, forward corollary**: forward products of the adjoints have terminal mean square
at most `(32C/c) ‖u‖²`. -/
theorem forward (h : RHyp w C c γ stop R v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) {X : Word d → ι → ℂ}
    (hX : ∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
      X (v ++ x ++ [i]) = (R (v ++ x)).opS i (X (v ++ x))) :
    tE stop (fun y => nsq w (X y)) v n ≤ 32 * C / c * nsq w (X v) := by
  have hw := h.w_nonneg
  set Y : Word d → ι → ℂ := fun y => Zrec stop R X y (n + v.length - y.length) with hYdef
  have hT := h.toTHyp_Zrec X
  have hterm : ∀ x : Word d, x.length ≤ n → (x.length = n ∨ stop (v ++ x) = true) →
      Y (v ++ x) = X (v ++ x) := by
    intro x hx ht
    simp only [hYdef]
    rcases ht with ht | ht
    · have : n + v.length - (v ++ x).length = 0 := by simp; omega
      rw [this]; rfl
    · exact Zrec_of_stop X ht _
  set T := tE stop (fun y => nsq w (X y)) v n
  have hYT : tE stop (fun y => nsq w (Y y)) v n = T :=
    tE_congr stop fun x hx ht => by simp only [hterm x hx ht]
  have hdual : (ip w (X v) (Y v)).re = T := by
    rw [duality n v h.row hX hT.recur]
    exact tE_congr stop fun x hx ht => by simp only [hterm x hx ht, re_ip_self]
  have hb := back hT hC hc hc1 hγ0 hK hsmall
  rw [hYT] at hb
  have hU := tS_nonneg' stop (SpN_nonneg (R := R) (Z := Y) hw) v n
  have hYv : nsq w (Y v) ≤ 32 * C / c * T := by linarith
  have hT0 : 0 ≤ T := tE_nonneg' stop (fun y => nsq_nonneg hw _) v n
  have hcs := norm_ip_sq_le hw (X v) (Y v)
  have habs : |T| ≤ ‖ip w (X v) (Y v)‖ := by rw [← hdual]; exact Complex.abs_re_le_norm _
  have hre : T ^ 2 ≤ ‖ip w (X v) (Y v)‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hX0 := nsq_nonneg hw (X v)
  have hC' : 0 ≤ 32 * C / c := by positivity
  have key : T ^ 2 ≤ (32 * C / c * nsq w (X v)) * T := by
    calc T ^ 2 ≤ nsq w (X v) * nsq w (Y v) := hre.trans hcs
      _ ≤ nsq w (X v) * (32 * C / c * T) := mul_le_mul_of_nonneg_left hYv hX0
      _ = (32 * C / c * nsq w (X v)) * T := by ring
  by_cases hTz : T = 0
  · rw [hTz]; positivity
  · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTz)
    have : T * T ≤ (32 * C / c * nsq w (X v)) * T := by rw [← sq]; exact key
    exact le_of_mul_le_mul_right this hTpos

end CriticalCounting.Walks.Prop31.Transport
