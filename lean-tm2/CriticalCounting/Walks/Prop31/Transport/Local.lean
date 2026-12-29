import CriticalCounting.Walks.Prop31.Transport.Hilb
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Transport/Local: one row of Lemma 7.1 — (eq:row), (eq:pert), (eq:square), (eq:weak)

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7):

> At each row let `K_i` be nonnegative diagonal operators and `B` a nonnegative diagonal
> multiplier satisfying
>   `E_i K_i² ≤ 1 − c B²,   1 − K̄ + max_i |1 − K_i|² ≤ C B²`.                       (eq:row)
> Put `b_u = ‖Bu‖`. Suppose the errors `A_i` in the row obey, for a seminorm `D` varying with the row,
>   `‖A_i u‖ + ‖A_i^* u‖ ≤ C(D(u) + γ b_u)`,
>   `|⟨w, Ā u⟩| ≤ C(D(w)D(u) + b_w D(u) + D(w) b_u + γ b_w b_u)`.                     (eq:pert)
> …
> *The local identity.* Put `Δ = E_i‖Z_i‖² − ‖Z‖²`. Completing the square gives
>   `Δ = E_i‖Z_i − K_i Z‖² + ⟨Z, (1 − E_i K_i²) Z⟩ − 2 Re⟨Z, E_i A_i Z_i⟩`.            (eq:square)
> The first two terms together are comparable to `e²` by (eq:row). … Consequently …
>   `Δ ≥ c e² − C D(Z)²,  |Δ| ≤ C S'`,  `|⟨w, Z − K̄ Z̄_child⟩| ≤ C(b_w + D(w)) √S'`.   (eq:weak)

Here a row is a structure `Row d ι` (`K i`, `A i`, adjoint data `As i`, `B`, `D`) and the
hypotheses are `RowHyp w C c γ R`.  Constants are explicit: with `η = c/(8C)` and
`γ ≤ c/(96 C²)`, `Δ ≥ (c/(8C)) e² − (176 C³/c) D(Z)²` and `|Δ| ≤ (176 C³/c) S'`
(`local_lower`, `local_abs`); `(eq:weak)` holds with constant `6C` (`local_weak`).

Deviations: `max_i` in (eq:row) is written `∀ i`; the adjoint `A_i^*` is data `As i` with
`⟪A_i u, z⟫ = ⟪u, As_i z⟫`; we assume `C ≥ 1`, `0 < c ≤ 1` (weakening `c`, enlarging `C`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Slot average of vectors. -/
def vavg (u : Fin d → ι → ℂ) : ι → ℂ := ((d : ℂ)⁻¹) • ∑ i, u i

/-- The data of one row: diagonal `K i`, `B`, errors `A i` with adjoint data `As i`, seminorm `D`. -/
structure Row (d : ℕ) (ι : Type*) where
  K : Fin d → ι → ℝ
  A : Fin d → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)
  As : Fin d → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)
  B : ι → ℝ
  D : Seminorm ℂ (ι → ℂ)

namespace Row

variable (R : Row d ι)

/-- `K̄ = E_i K_i`. -/
def Kbar : ι → ℝ := fun x => (∑ i, R.K i x) / d

/-- `E_i K_i²`. -/
def K2 : ι → ℝ := fun x => (∑ i, R.K i x ^ 2) / d

/-- `Ā u = E_i A_i u`. -/
def Abar (u : ι → ℂ) : ι → ℂ := vavg fun i => R.A i u

/-- The row operator `K_i + A_i`. -/
def op (i : Fin d) (u : ι → ℂ) : ι → ℂ := dg (R.K i) u + R.A i u

/-- Its adjoint `K_i + A_i^*`. -/
def opS (i : Fin d) (u : ι → ℂ) : ι → ℂ := dg (R.K i) u + R.As i u

end Row

/-- The hypotheses (eq:row), (eq:pert) at one row, with the adjoint relation. -/
structure RowHyp (w : ι → ℝ) (C c γ : ℝ) (R : Row d ι) : Prop where
  K_nonneg : ∀ i x, 0 ≤ R.K i x
  B_nonneg : ∀ x, 0 ≤ R.B x
  row1 : ∀ x, R.K2 x ≤ 1 - c * R.B x ^ 2
  row2 : ∀ i x, (1 - R.Kbar x) + (1 - R.K i x) ^ 2 ≤ C * R.B x ^ 2
  adj : ∀ i u z, ip w (R.A i u) z = ip w u (R.As i z)
  pert1 : ∀ i u, nrm w (R.A i u) + nrm w (R.As i u) ≤ C * (R.D u + γ * nrm w (dg R.B u))
  pert2 : ∀ z u, ‖ip w z (R.Abar u)‖ ≤ C * (R.D z * R.D u + nrm w (dg R.B z) * R.D u +
    R.D z * nrm w (dg R.B u) + γ * nrm w (dg R.B z) * nrm w (dg R.B u))

/-- `e² = E_i‖Z_i − Z‖² + ‖BZ‖²`. -/
def eSq (w : ι → ℝ) (R : Row d ι) (z : ι → ℂ) (zc : Fin d → ι → ℂ) : ℝ :=
  (∑ i, nsq w (zc i - z)) / d + nsq w (dg R.B z)

/-- `S' = e² + D(Z)²`. -/
def Sp (w : ι → ℝ) (R : Row d ι) (z : ι → ℂ) (zc : Fin d → ι → ℂ) : ℝ :=
  eSq w R z zc + R.D z ^ 2

/-- `Δ = E_i‖Z_i‖² − ‖Z‖²`. -/
def Dlt (w : ι → ℝ) (z : ι → ℂ) (zc : Fin d → ι → ℂ) : ℝ := (∑ i, nsq w (zc i)) / d - nsq w z

/-! ### Elementary inequalities -/

lemma amgm {x y t : ℝ} (ht : 0 < t) : 2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
  have h : 0 ≤ (t * x - y) ^ 2 / t := by positivity
  have : (t * x - y) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * x * y := by field_simp; ring
  linarith

lemma avg_sq_le [NeZero d] (a : Fin d → ℝ) : ((∑ i, a i) / d) ^ 2 ≤ (∑ i, a i ^ 2) / d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := a)
  simp only [card_univ, Fintype.card_fin] at this
  rw [div_pow, div_le_div_iff₀ (by positivity) hd]
  nlinarith

/-! ### Slot averages -/

section avg
variable [NeZero d]

lemma ip_vavg_right (w : ι → ℝ) (z : ι → ℂ) (u : Fin d → ι → ℂ) :
    ip w z (vavg u) = (∑ i, ip w z (u i)) / d := by
  rw [vavg, ip_smul_right, ip_sum_right, div_eq_inv_mul]

lemma re_ip_vavg_right (w : ι → ℝ) (z : ι → ℂ) (u : Fin d → ι → ℂ) :
    (ip w z (vavg u)).re = (∑ i, (ip w z (u i)).re) / d := by
  rw [ip_vavg_right, Complex.div_natCast_re, Complex.re_sum]

lemma norm_ip_vavg_le (w : ι → ℝ) (z : ι → ℂ) (u : Fin d → ι → ℂ) :
    ‖ip w z (vavg u)‖ ≤ (∑ i, ‖ip w z (u i)‖) / d := by
  rw [ip_vavg_right, norm_div, Complex.norm_natCast]
  gcongr; exact norm_sum_le _ _

lemma vavg_add (u u' : Fin d → ι → ℂ) : vavg (fun i => u i + u' i) = vavg u + vavg u' := by
  simp only [vavg, sum_add_distrib, smul_add]

lemma vavg_sub (u u' : Fin d → ι → ℂ) : vavg (fun i => u i - u' i) = vavg u - vavg u' := by
  simp only [vavg, sum_sub_distrib, smul_sub]

lemma vavg_const (u : ι → ℂ) : vavg (fun _ : Fin d => u) = u := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [vavg, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hd, one_smul]

lemma vavg_dg (k : Fin d → ι → ℝ) (u : ι → ℂ) :
    vavg (fun i => dg (k i) u) = dg (fun x => (∑ i, k i x) / d) u := by
  ext x
  simp only [vavg, Pi.smul_apply, Finset.sum_apply, dg_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast, ← sum_mul]
  ring

lemma dg_vavg (k : ι → ℝ) (u : Fin d → ι → ℂ) : dg k (vavg u) = vavg (fun i => dg k (u i)) := by
  ext x; simp only [vavg, dg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => by ring

end avg

/-! ### Consequences of (eq:row) -/

section facts
variable [NeZero d] {w : ι → ℝ} {C c γ : ℝ} {R : Row d ι} (h : RowHyp w C c γ R)
include h

lemma RowHyp.Kbar_nonneg (x : ι) : 0 ≤ R.Kbar x :=
  div_nonneg (sum_nonneg fun i _ => h.K_nonneg i x) (Nat.cast_nonneg _)

lemma RowHyp.Kbar_sq_le_K2 (x : ι) : R.Kbar x ^ 2 ≤ R.K2 x := avg_sq_le _

lemma RowHyp.K2_le_one (hc : 0 ≤ c) (x : ι) : R.K2 x ≤ 1 := by
  have := h.row1 x; nlinarith [sq_nonneg (R.B x)]

lemma RowHyp.Kbar_le_one (hc : 0 ≤ c) (x : ι) : R.Kbar x ≤ 1 := by
  have h1 := h.Kbar_sq_le_K2 x; have h2 := h.K2_le_one hc x
  nlinarith [h.Kbar_nonneg x]

lemma RowHyp.one_sub_Kbar_le (x : ι) : 1 - R.Kbar x ≤ C * R.B x ^ 2 := by
  have := h.row2 ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ x; nlinarith [sq_nonneg (1 - R.K ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ x)]

lemma RowHyp.one_sub_K_sq_le (hc : 0 ≤ c) (i : Fin d) (x : ι) :
    (1 - R.K i x) ^ 2 ≤ C * R.B x ^ 2 := by
  have := h.row2 i x; have := h.Kbar_le_one hc x; linarith

lemma RowHyp.cB_le (x : ι) : c * R.B x ^ 2 ≤ 1 - R.K2 x := by linarith [h.row1 x]

lemma RowHyp.cB_le_Kbar (x : ι) : c * R.B x ^ 2 ≤ 1 - R.Kbar x ^ 2 := by
  linarith [h.row1 x, h.Kbar_sq_le_K2 x]

lemma RowHyp.one_sub_K2_le (x : ι) : 1 - R.K2 x ≤ 2 * C * R.B x ^ 2 := by
  have h1 := h.Kbar_sq_le_K2 x; have h2 := h.one_sub_Kbar_le x
  nlinarith [sq_nonneg (1 - R.Kbar x)]

lemma RowHyp.K_sub_Kbar_sq_le (hc : 0 ≤ c) (i : Fin d) (x : ι) :
    (R.K i x - R.Kbar x) ^ 2 ≤ 4 * C * R.B x ^ 2 := by
  have h1 := h.one_sub_K_sq_le hc i x
  have h2 := h.one_sub_Kbar_le x
  have h3 := h.Kbar_le_one hc x
  have h4 : (1 - R.Kbar x) ^ 2 ≤ C * R.B x ^ 2 := by nlinarith [h.Kbar_nonneg x]
  nlinarith [sq_nonneg (R.K i x - 1 + (1 - R.Kbar x)), sq_nonneg (1 - R.K i x - (1 - R.Kbar x))]

end facts

/-! ### The local identity (eq:square) and its consequences -/

section square
variable [NeZero d] (w : ι → ℝ) (R : Row d ι) (z : ι → ℂ) (zc : Fin d → ι → ℂ)

lemma qf_K2 : qf w R.K2 z = (∑ i, qf w (R.K i * R.K i) z) / d := by
  have key : ∀ x, w x * R.K2 x * ‖z x‖ ^ 2 =
      (∑ i, w x * (R.K i * R.K i) x * ‖z x‖ ^ 2) / d := by
    intro x
    simp only [Row.K2, Pi.mul_apply]
    rw [mul_div_assoc', div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact sum_congr rfl fun i _ => by ring
  unfold qf
  rw [Finset.sum_congr rfl fun x _ => key x, ← Finset.sum_div, Finset.sum_comm]

/-- **(eq:square)**. -/
lemma local_square (hz : z = vavg fun i => R.op i (zc i)) :
    Dlt w z zc = (∑ i, nsq w (zc i - dg (R.K i) z)) / d + qf w (1 - R.K2) z
      - 2 * (ip w z (vavg fun i => R.A i (zc i))).re := by
  have h1 : ∀ i, nsq w (zc i - dg (R.K i) z) =
      nsq w (zc i) + qf w (R.K i * R.K i) z - 2 * (ip w z (dg (R.K i) (zc i))).re := by
    intro i; rw [nsq_sub, nsq_dg, re_ip_comm, ip_dg_left]
  have h2 : (∑ i, (ip w z (dg (R.K i) (zc i))).re) / d =
      nsq w z - (ip w z (vavg fun i => R.A i (zc i))).re := by
    rw [← re_ip_vavg_right]
    have : vavg (fun i => dg (R.K i) (zc i)) = z - vavg fun i => R.A i (zc i) := by
      conv_rhs => rw [hz]
      simp only [Row.op]; rw [vavg_add]; abel
    rw [this, ip_sub_right, Complex.sub_re, re_ip_self]
  have h4 : qf w (1 - R.K2) z = nsq w z - qf w R.K2 z := by rw [qf_sub, ← nsq_eq_qf_one]
  simp only [Dlt, h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, h4, qf_K2]
  rw [show ∀ a b e : ℝ, (a + b - 2 * e) / (d : ℝ) = a / d + b / d - 2 * (e / d) from
    fun a b e => by ring, h2]
  ring

variable {w R z zc} {C c γ : ℝ}

lemma nsq_dg_one_sub_K_le (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hc : 0 ≤ c) (i : Fin d) :
    nsq w (dg (1 - R.K i) z) ≤ C * nsq w (dg R.B z) := by
  rw [nsq_dg, nsq_dg, ← qf_smul]
  refine qf_mono hw (fun x => ?_) z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  have := h.one_sub_K_sq_le hc i x; nlinarith

lemma local_Q_le (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hc : 0 ≤ c) (hC : 1 ≤ C) :
    (∑ i, nsq w (zc i - dg (R.K i) z)) / d + qf w (1 - R.K2) z ≤ 4 * C * eSq w R z zc := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have e1 : ∀ i, nsq w (zc i - dg (R.K i) z) ≤ 2 * nsq w (zc i - z) + 2 * (C * nsq w (dg R.B z)) := by
    intro i
    have : zc i - dg (R.K i) z = (zc i - z) + dg (1 - R.K i) z := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply, dg_apply, Pi.one_apply, Complex.ofReal_sub,
        Complex.ofReal_one]; ring
    rw [this]
    exact (nsq_add_le hw _ _).trans (by gcongr; exact nsq_dg_one_sub_K_le hw h hc i)
  have e2 : qf w (1 - R.K2) z ≤ 2 * C * nsq w (dg R.B z) := by
    rw [nsq_dg, ← qf_smul]
    refine qf_mono hw (fun x => ?_) z
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have := h.one_sub_K2_le x; nlinarith
  have e3 : (∑ i, nsq w (zc i - dg (R.K i) z)) / d ≤
      2 * ((∑ i, nsq w (zc i - z)) / d) + 2 * (C * nsq w (dg R.B z)) := by
    rw [div_le_iff₀ hd]
    calc ∑ i, nsq w (zc i - dg (R.K i) z) ≤ ∑ i : Fin d, (2 * nsq w (zc i - z) + 2 * (C * nsq w (dg R.B z))) :=
          sum_le_sum fun i _ => e1 i
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hN : 0 ≤ (∑ i, nsq w (zc i - z)) / d := div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le
  have hb : 0 ≤ nsq w (dg R.B z) := nsq_nonneg hw _
  unfold eSq; nlinarith

lemma local_Q_ge (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hc : 0 < c) (hc1 : c ≤ 1)
    (hC : 1 ≤ C) :
    c / (4 * C) * eSq w R z zc ≤ (∑ i, nsq w (zc i - dg (R.K i) z)) / d + qf w (1 - R.K2) z := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set N := (∑ i, nsq w (zc i - z)) / d
  set Q1 := (∑ i, nsq w (zc i - dg (R.K i) z)) / d
  set b2 := nsq w (dg R.B z)
  have e1 : ∀ i, nsq w (zc i - z) ≤ 2 * nsq w (zc i - dg (R.K i) z) + 2 * (C * b2) := by
    intro i
    have : zc i - z = (zc i - dg (R.K i) z) - dg (1 - R.K i) z := by
      ext x; simp only [Pi.sub_apply, dg_apply, Pi.one_apply, Complex.ofReal_sub,
        Complex.ofReal_one]; ring
    rw [this]
    exact (nsq_sub_le hw _ _).trans (by gcongr; exact nsq_dg_one_sub_K_le hw h hc.le i)
  have e2 : N ≤ 2 * Q1 + 2 * (C * b2) := by
    simp only [N, Q1]; rw [div_le_iff₀ hd]
    calc ∑ i, nsq w (zc i - z) ≤ ∑ i : Fin d, (2 * nsq w (zc i - dg (R.K i) z) + 2 * (C * b2)) :=
          sum_le_sum fun i _ => e1 i
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have e3 : c * b2 ≤ qf w (1 - R.K2) z := by
    simp only [b2]; rw [nsq_dg, ← qf_smul]
    refine qf_mono hw (fun x => ?_) z
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have := h.cB_le x; nlinarith
  have hQ1 : 0 ≤ Q1 := div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le
  have hb : 0 ≤ b2 := nsq_nonneg hw _
  set t := c / (2 * C) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have htC : t * C = c / 2 := by rw [ht]; field_simp
  have e4 : t * (N / 2 - C * b2) ≤ Q1 := by
    have : N / 2 - C * b2 ≤ Q1 := by linarith
    calc t * (N / 2 - C * b2) ≤ t * Q1 := mul_le_mul_of_nonneg_left this ht0
      _ ≤ Q1 := by nlinarith
  have e5 : c / (4 * C) = t / 2 := by rw [ht]; field_simp; ring
  have htc : t ≤ c := by rw [ht, div_le_iff₀ (by positivity)]; nlinarith
  have htb : t * b2 ≤ c * b2 := mul_le_mul_of_nonneg_right htc hb
  unfold eSq; rw [e5]
  show t / 2 * (N + b2) ≤ Q1 + qf w (1 - R.K2) z
  linear_combination e4 + e3 + (1 / 2 : ℝ) * htb + b2 * htC

end square

/-! ### The cross term, (eq:square) consequences, (eq:weak) -/

section cross
variable [NeZero d] {w : ι → ℝ} {R : Row d ι} {z : ι → ℂ} {zc : Fin d → ι → ℂ} {C c γ : ℝ}

lemma RowHyp.ip_A_right (h : RowHyp w C c γ R) (i : Fin d) (p v : ι → ℂ) :
    ip w p (R.A i v) = ip w (R.As i p) v := by
  rw [← conj_ip w (R.A i v) p, h.adj, conj_ip]

lemma RowHyp.nrm_As_le (h : RowHyp w C c γ R) (i : Fin d) (u : ι → ℂ) :
    nrm w (R.As i u) ≤ C * (R.D u + γ * nrm w (dg R.B u)) := by
  have := h.pert1 i u; linarith [nrm_nonneg (w := w) (R.A i u)]

lemma RowHyp.nrm_A_le (h : RowHyp w C c γ R) (i : Fin d) (u : ι → ℂ) :
    nrm w (R.A i u) ≤ C * (R.D u + γ * nrm w (dg R.B u)) := by
  have := h.pert1 i u; linarith [nrm_nonneg (w := w) (R.As i u)]

/-- The average child distance `E_i‖Z_i − Z‖` is at most `(E_i‖Z_i − Z‖²)^{1/2}`. -/
lemma avg_nrm_sq_le (hw : ∀ x, 0 ≤ w x) (z : ι → ℂ) (zc : Fin d → ι → ℂ) :
    ((∑ i, nrm w (zc i - z)) / d) ^ 2 ≤ (∑ i, nsq w (zc i - z)) / d := by
  have := avg_sq_le (d := d) fun i => nrm w (zc i - z)
  simpa only [nrm_sq hw] using this

lemma abs_re_ip_vavg_A_le (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (p : ι → ℂ)
    (v : Fin d → ι → ℂ) :
    ‖ip w p (vavg fun i => R.A i (v i))‖ ≤
      C * (R.D p + γ * nrm w (dg R.B p)) * ((∑ i, nrm w (v i)) / d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine (norm_ip_vavg_le w p _).trans ?_
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hd, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [h.ip_A_right]
  refine (norm_ip_le hw _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (h.nrm_As_le i p) (nrm_nonneg _)

lemma cross_arith {C γ η D b es N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 1 ≤ C)
    (hγ : 12 * C * γ ≤ η) (hb : 0 ≤ b) (hes : 0 ≤ es)
    (hesN : es ^ 2 ≤ N) :
    2 * (C * (D * D + b * D + D * b + γ * b * b)) + 2 * (C * (D + γ * b) * es) ≤
      η * (N + b ^ 2) + 22 * (C ^ 2 / η) * D ^ 2 := by
  have a1 : 2 * b * (2 * C * D) ≤ η / 4 * b ^ 2 + (2 * C * D) ^ 2 / (η / 4) := amgm (by positivity)
  have a2 : 2 * es * (C * D) ≤ η / 4 * es ^ 2 + (C * D) ^ 2 / (η / 4) := amgm (by positivity)
  have e1 : (2 * C * D) ^ 2 / (η / 4) = 16 * (C ^ 2 / η) * D ^ 2 := by
    rw [div_div_eq_mul_div]; ring
  have e2 : (C * D) ^ 2 / (η / 4) = 4 * (C ^ 2 / η) * D ^ 2 := by
    rw [div_div_eq_mul_div]; ring
  rw [e1] at a1; rw [e2] at a2
  have a3 : 2 * b * es ≤ b ^ 2 + es ^ 2 := by nlinarith [sq_nonneg (b - es)]
  have a4 : C ≤ C ^ 2 / η := by rw [le_div_iff₀ hη]; nlinarith
  have g1 : C * γ ≤ η / 12 := by linarith
  have g2 : C * γ * (b * b) ≤ η / 12 * (b * b) := mul_le_mul_of_nonneg_right g1 (mul_nonneg hb hb)
  have g3 : C * γ * (b * es) ≤ η / 12 * (b * es) := mul_le_mul_of_nonneg_right g1 (mul_nonneg hb hes)
  have g4 : C * D ^ 2 ≤ C ^ 2 / η * D ^ 2 := mul_le_mul_of_nonneg_right a4 (sq_nonneg D)
  have g5 : η / 12 * (2 * b * es) ≤ η / 12 * (b ^ 2 + es ^ 2) :=
    mul_le_mul_of_nonneg_left a3 (by positivity)
  have g6 : η * es ^ 2 ≤ η * N := mul_le_mul_of_nonneg_left hesN hη.le
  have g7 : 0 ≤ η * b ^ 2 := by positivity
  have g8 : 0 ≤ η * es ^ 2 := by positivity
  linarith

/-- The cross term of (eq:square): `|2 Re⟨Z, E_i A_i Z_i⟩| ≤ η e² + (22 C²/η) D(Z)²`
for `γ ≤ η/(12C)`. -/
lemma local_cross (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hγ : 12 * C * γ ≤ η) :
    |2 * (ip w z (vavg fun i => R.A i (zc i))).re| ≤
      η * eSq w R z zc + 22 * (C ^ 2 / η) * R.D z ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsplit : vavg (fun i => R.A i (zc i)) = R.Abar z + vavg fun i => R.A i (zc i - z) := by
    simp only [Row.Abar, map_sub]; rw [vavg_sub]; abel
  set D := R.D z with hDdef
  set b := nrm w (dg R.B z) with hbdef
  set N := (∑ i, nsq w (zc i - z)) / d with hN
  set es := (∑ i, nrm w (zc i - z)) / d with hes
  have hD : 0 ≤ D := apply_nonneg _ _
  have hb : 0 ≤ b := nrm_nonneg _
  have hes0 : 0 ≤ es := div_nonneg (sum_nonneg fun i _ => nrm_nonneg _) hd.le
  have hesN : es ^ 2 ≤ N := avg_nrm_sq_le hw z zc
  have h1 : |(ip w z (R.Abar z)).re| ≤ C * (D * D + b * D + D * b + γ * b * b) :=
    (Complex.abs_re_le_norm _).trans (h.pert2 z z)
  have h2 : |(ip w z (vavg fun i => R.A i (zc i - z))).re| ≤ C * (D + γ * b) * es :=
    (Complex.abs_re_le_norm _).trans (abs_re_ip_vavg_A_le hw h z _)
  have hb2 : nsq w (dg R.B z) = b ^ 2 := (nrm_sq hw _).symm
  have hfin : |2 * (ip w z (vavg fun i => R.A i (zc i))).re| ≤
      2 * (C * (D * D + b * D + D * b + γ * b * b)) + 2 * (C * (D + γ * b) * es) := by
    rw [hsplit, ip_add_right, Complex.add_re, abs_mul, abs_two]
    have := abs_add_le (ip w z (R.Abar z)).re (ip w z (vavg fun i => R.A i (zc i - z))).re
    linarith
  unfold eSq; rw [← hN, hb2]
  exact hfin.trans (cross_arith hη hη1 hC hγ hb hes0 hesN)

/-- (eq:square), lower bound: `Δ ≥ (c/(8C)) e² − (176 C³/c) D(Z)²` for `γ ≤ c/(96C²)`. -/
lemma local_lower (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hγ : 96 * C ^ 2 * γ ≤ c)
    (hz : z = vavg fun i => R.op i (zc i)) :
    c / (8 * C) * eSq w R z zc - 176 * C ^ 3 / c * R.D z ^ 2 ≤ Dlt w z zc := by
  have hη : 0 < c / (8 * C) := by positivity
  have hη1 : c / (8 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hγ' : 12 * C * γ ≤ c / (8 * C) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hx := local_cross (zc := zc) (z := z) hw h hC hη hη1 hγ'
  have hQ := local_Q_ge (zc := zc) (z := z) hw h hc hc1 hC
  have e : 22 * (C ^ 2 / (c / (8 * C))) = 176 * C ^ 3 / c := by field_simp; ring
  rw [e] at hx
  rw [local_square w R z zc hz]
  have e2 : c / (4 * C) = 2 * (c / (8 * C)) := by field_simp; ring
  rw [e2] at hQ
  have := le_abs_self (2 * (ip w z (vavg fun i => R.A i (zc i))).re)
  linarith

/-- (eq:square), two-sided bound: `|Δ| ≤ (176 C³/c) S'` for `γ ≤ c/(96C²)`. -/
lemma local_abs (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hγ : 96 * C ^ 2 * γ ≤ c)
    (hz : z = vavg fun i => R.op i (zc i)) :
    |Dlt w z zc| ≤ 176 * C ^ 3 / c * Sp w R z zc := by
  have hη : 0 < c / (8 * C) := by positivity
  have hη1 : c / (8 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hγ' : 12 * C * γ ≤ c / (8 * C) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hx := local_cross (zc := zc) (z := z) hw h hC hη hη1 hγ'
  have hQ := local_Q_le (zc := zc) (z := z) hw h hc.le hC
  have hQ0 : 0 ≤ (∑ i, nsq w (zc i - dg (R.K i) z)) / d + qf w (1 - R.K2) z := by
    have := local_Q_ge (zc := zc) (z := z) hw h hc hc1 hC
    have : 0 ≤ eSq w R z zc := by
      unfold eSq
      exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _))
        (nsq_nonneg hw _)
    nlinarith [div_pos hc (by positivity : (0 : ℝ) < 4 * C)]
  have e : 22 * (C ^ 2 / (c / (8 * C))) = 176 * C ^ 3 / c := by field_simp; ring
  rw [e] at hx
  have he : 0 ≤ eSq w R z zc := by
    unfold eSq
    exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _))
      (nsq_nonneg hw _)
  have hk : 4 * C + c / (8 * C) ≤ 176 * C ^ 3 / c := by
    have h1 : c / (8 * C) ≤ C := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 5 * C ≤ 176 * C ^ 3 / c := by
      rw [le_div_iff₀ hc]; nlinarith [mul_le_mul_of_nonneg_left hc1 (by positivity : (0:ℝ) ≤ 5 * C)]
    linarith
  rw [local_square w R z zc hz, Sp]
  rw [abs_le]; constructor
  · have := le_abs_self (2 * (ip w z (vavg fun i => R.A i (zc i))).re)
    have : 0 ≤ 176 * C ^ 3 / c * R.D z ^ 2 := by positivity
    nlinarith
  · have := neg_abs_le (2 * (ip w z (vavg fun i => R.A i (zc i))).re)
    nlinarith

lemma nrm_le_of_nsq_le (hw : ∀ x, 0 ≤ w x) {u v : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : nsq w u ≤ a ^ 2 * nsq w v) : nrm w u ≤ a * nrm w v := by
  unfold nrm
  calc √(nsq w u) ≤ √(a ^ 2 * nsq w v) := Real.sqrt_le_sqrt h
    _ = a * √(nsq w v) := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma RowHyp.nrm_dg_K_sub_Kbar_le (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hc : 0 ≤ c)
    (hC : 1 ≤ C) (i : Fin d) (p : ι → ℂ) :
    nrm w (dg (R.K i - R.Kbar) p) ≤ 2 * C * nrm w (dg R.B p) := by
  refine nrm_le_of_nsq_le hw (by linarith) ?_
  rw [nsq_dg, nsq_dg, ← qf_smul]
  refine qf_mono hw (fun x => ?_) p
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := h.K_sub_Kbar_sq_le hc i x
  have h2 : 4 * C * R.B x ^ 2 ≤ (2 * C) ^ 2 * R.B x ^ 2 := by
    have : 4 * C ≤ (2 * C) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  nlinarith

lemma weak_identity (hz : z = vavg fun i => R.op i (zc i)) :
    z - dg R.Kbar (vavg zc) = vavg (fun i => dg (R.K i - R.Kbar) (zc i - z)) +
      vavg (fun i => R.A i (zc i - z)) + R.Abar z := by
  have e1 : vavg (fun i => dg (R.K i - R.Kbar) (zc i - z)) =
      vavg (fun i => dg (R.K i) (zc i)) - dg R.Kbar (vavg zc) := by
    have : (fun i => dg (R.K i - R.Kbar) (zc i - z)) = fun i =>
        (dg (R.K i) (zc i) - dg R.Kbar (zc i)) - (dg (R.K i) z - dg R.Kbar z) := by
      funext i; rw [dg_sub_left, dg_sub, dg_sub]; abel
    rw [this, vavg_sub, vavg_sub, vavg_sub, vavg_dg, dg_vavg, vavg_const]
    have : dg (fun x => (∑ i, R.K i x) / d) z = dg R.Kbar z := rfl
    rw [this]; abel
  have e2 : vavg (fun i => R.A i (zc i - z)) + R.Abar z = vavg fun i => R.A i (zc i) := by
    simp only [Row.Abar, map_sub]; rw [vavg_sub]; abel
  rw [e1, add_assoc, e2]
  conv_lhs => rw [hz]
  simp only [Row.op]; rw [vavg_add]; abel

lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma weak_arith {C γ bp Dp D b es : ℝ} (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbp : 0 ≤ bp) (hDp : 0 ≤ Dp) (hD : 0 ≤ D) (hb : 0 ≤ b) (hes : 0 ≤ es) :
    2 * C * bp * es + C * (Dp + γ * bp) * es + C * (Dp * D + bp * D + Dp * b + γ * bp * b) ≤
      3 * C * (bp + Dp) * (es + D + b) := by
  have h1 : 0 ≤ C * bp * es * (1 - γ) := by
    have := sub_nonneg.mpr hγ1; positivity
  have h2 : 0 ≤ C * bp * b * (3 - γ) := by
    have : 0 ≤ 3 - γ := by linarith
    positivity
  have h3 : 0 ≤ C * Dp * es := by positivity
  have h4 : 0 ≤ C * bp * D := by positivity
  have h5 : 0 ≤ C * Dp * D := by positivity
  have h6 : 0 ≤ C * Dp * b := by positivity
  nlinarith

/-- **(eq:weak)**: `|⟨p, Z − K̄ Z̄⟩| ≤ 6C (b_p + D(p)) √S'` (paper: constant `C`). -/
lemma local_weak (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hz : z = vavg fun i => R.op i (zc i)) (p : ι → ℂ) :
    ‖ip w p (z - dg R.Kbar (vavg zc))‖ ≤
      6 * C * (nrm w (dg R.B p) + R.D p) * √(Sp w R z zc) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set bp := nrm w (dg R.B p)
  set Dp := R.D p
  set D := R.D z
  set b := nrm w (dg R.B z)
  set es := (∑ i, nrm w (zc i - z)) / d
  have hbp : 0 ≤ bp := nrm_nonneg _
  have hDp : 0 ≤ Dp := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  have hb : 0 ≤ b := nrm_nonneg _
  have hes : 0 ≤ es := div_nonneg (sum_nonneg fun i _ => nrm_nonneg _) hd.le
  have hesN : es ^ 2 ≤ (∑ i, nsq w (zc i - z)) / d := avg_nrm_sq_le hw z zc
  have T1 : ‖ip w p (vavg fun i => dg (R.K i - R.Kbar) (zc i - z))‖ ≤ 2 * C * bp * es := by
    refine (norm_ip_vavg_le w p _).trans ?_
    rw [show 2 * C * bp * es = (∑ i, 2 * C * bp * nrm w (zc i - z)) / d by
      rw [← mul_sum, mul_div_assoc]]
    gcongr with i
    rw [← ip_dg_left]
    exact (norm_ip_le hw _ _).trans (mul_le_mul_of_nonneg_right
      (h.nrm_dg_K_sub_Kbar_le hw hc hC i p) (nrm_nonneg _))
  have T2 := abs_re_ip_vavg_A_le hw h p fun i => zc i - z
  have T3 := h.pert2 p z
  rw [weak_identity hz, ip_add_right, ip_add_right]
  have hsum : ∀ a1 a2 a3 : ℂ, ‖a1 + a2 + a3‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ := fun a1 a2 a3 => by
    linarith [norm_add_le (a1 + a2) a3, norm_add_le a1 a2]
  refine (hsum _ _ _).trans ?_
  -- arithmetic
  have hSeq : Sp w R z zc = (∑ i, nsq w (zc i - z)) / d + b ^ 2 + D ^ 2 := by
    unfold Sp eSq; rw [nrm_sq hw]
  have hS0 : 0 ≤ Sp w R z zc := by
    rw [hSeq]
    have : 0 ≤ (∑ i, nsq w (zc i - z)) / d :=
      div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le
    positivity
  have hS : (es + D + b) ^ 2 ≤ 4 * Sp w R z zc := by
    have := sq_add3_le es D b
    rw [hSeq]; nlinarith [sq_nonneg D, sq_nonneg b]
  have hsq : es + D + b ≤ 2 * √(Sp w R z zc) := by
    have : es + D + b ≤ √(4 * Sp w R z zc) := Real.le_sqrt_of_sq_le hS
    rwa [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have k1 := weak_arith (C := C) (γ := γ) (by linarith) hγ0 hγ1 hbp hDp hD hb hes
  have k2 : 3 * C * (bp + Dp) * (es + D + b) ≤ 3 * C * (bp + Dp) * (2 * √(Sp w R z zc)) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

end cross

end CriticalCounting.Walks.Prop31.Transport
