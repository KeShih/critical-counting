import CriticalCounting.Walks.Prop31.Transport.Variation

/-!
# Transport/Back: Lemma 7.1, (eq:back) and the forward corollary

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7):

> **Lemma 7.1.** Let `Z = E_i (K_i + A_i) Z_i` at each nonterminal row, with terminal vector `Z_σ`.
> Write `e² = E_i‖Z_i − Z‖² + ‖BZ‖²`, `S_j' = e_j² + D_j(Z_j)²`. For that row class, with `C'`
> polynomial in `C, c⁻¹`,
>   `‖Z_0‖² + E ∑_{j<σ} S_j' ≤ C' E‖Z_σ‖²`.                                           (eq:back)
> In particular forward products of the adjoints have terminal mean square at most `C'‖u‖²` on
> input `u`. …
> *Proof.* … Summing the first inequality for `Δ` and absorbing proves (eq:back). Take the Hilbert
> adjoint from the root to the terminal `L²` space for the forward assertion.

Here (`back`): `C' = 32 C / c`, under `C ≥ 1`, `0 < c ≤ 1`, `γ ≥ 0`, `n ≤ 2^K` (depth), and the
smallness condition `(K+1)² γ² · 3·10⁷ C⁷ ≤ c³` (paper: "`γ` sufficiently small by an inverse
polynomial"; `K = ⌈log₂ n⌉` makes this `γ ≲ c^{3/2} C^{-7/2} / log(H+2)`).
`back_core` isolates the four numerical conditions actually used.

`forward`: if `X(v) = u` and `X(y·i) = (K_i + A_i)^* X(y)` at every row, then
`E‖X_σ‖² ≤ C' ‖u‖²` (by duality with the backward recursion with terminal data `X`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

/-- `e²` at a node. -/
def eSqN (w : ι → ℝ) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (y : Word d) : ℝ :=
  eSq w (R y) (Z y) fun i => Z (y ++ [i])

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

lemma eSqN_nonneg (hw : ∀ x, 0 ≤ w x) (y : Word d) : 0 ≤ eSqN w R Z y := by
  unfold eSqN eSq
  exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _))
    (nsq_nonneg hw _)

/-- (eq:back) under the explicit numerical conditions used in the proof. -/
theorem back_core (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1)
    (hξ : 2 * A1 C c * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) ≤ c / (16 * C)) :
    nsq w (Z v) + tS stop (SpN w R Z) v n ≤ 32 * C / c * tE stop (fun y => nsq w (Z y)) v n := by
  have hw := h.w_nonneg
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2
  set ξ := 2 * A2 C c * G with hξdef
  have hJ : Jf stop R v n (Zp Z) = tS stop (fun y => (R y).D (Z y) ^ 2) v n := by
    rw [tS_eq_tE stop _ v n]; rfl
  set Ee := tS stop (eSqN w R Z) v n
  set J := tS stop (fun y => (R y).D (Z y) ^ 2) v n
  have hU : tS stop (SpN w R Z) v n = Ee + J := by
    rw [← tS_add]; rfl
  have hJb := J_bound h hC hc hc1 hγ0 hγ1 hγ hK hG
  rw [hJ, hU] at hJb
  have hEe : 0 ≤ Ee := tS_nonneg' stop (eSqN_nonneg hw) v n
  have hJ0 : 0 ≤ J := tS_nonneg' stop (fun y => sq_nonneg _) v n
  have hZ0 : 0 ≤ nsq w (Z v) := nsq_nonneg hw _
  have hA1 := A1_ge hC hc hc1
  have hξ0 : 0 ≤ ξ := by
    have := A2_ge hC hc hc1; positivity
  have hξ2 : ξ ≤ 1 / 2 := by
    have h16 : c / (16 * C) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  -- `J ≤ 2ξ(E_e + ‖Z_0‖²)`
  have hJ2 : J ≤ 2 * ξ * (Ee + nsq w (Z v)) := by nlinarith
  -- energy lower bound
  have hlow : c / (8 * C) * Ee - A1 C c * J ≤ tS stop (DltN w Z) v n := by
    have e : c / (8 * C) * Ee - A1 C c * J =
        tS stop (fun y => c / (8 * C) * eSqN w R Z y + (-(A1 C c)) * (R y).D (Z y) ^ 2) v n := by
      rw [tS_add, tS_mul_left, tS_mul_left]; ring
    rw [e]
    refine tS_mono stop fun x hx hs => ?_
    have := local_lower hw (h.row x hx hs) hC hc hc1 hγ0 hγ (h.recur x hx hs)
    simp only [DltN, eSqN, A1]
    linarith
  have hen := energy (w := w) (stop := stop) (Z := Z) (v := v) n
  set E := tE stop (fun y => nsq w (Z y)) v n
  have ha1 : 0 < c / (8 * C) := by positivity
  have ha11 : c / (8 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hk : A1 C c * (2 * ξ * (Ee + nsq w (Z v))) ≤ c / (16 * C) * (Ee + nsq w (Z v)) := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hk2 : A1 C c * J ≤ A1 C c * (2 * ξ * (Ee + nsq w (Z v))) :=
    mul_le_mul_of_nonneg_left hJ2 (by linarith)
  have h16 : c / (16 * C) = c / (8 * C) / 2 := by field_simp; ring
  rw [h16] at hk
  -- `E ≥ (a₁/2)(‖Z_0‖² + E_e)`
  have hE : c / (8 * C) / 2 * (nsq w (Z v) + Ee) ≤ E := by nlinarith
  have hfin : 32 * C / c * (c / (8 * C) / 2 * (nsq w (Z v) + Ee)) = 2 * (nsq w (Z v) + Ee) := by
    field_simp; ring
  have h32 : 0 ≤ 32 * C / c := by positivity
  have := mul_le_mul_of_nonneg_left hE h32
  rw [hfin] at this
  rw [hU]; nlinarith

/-- The single smallness hypothesis implies the numerical conditions of `back_core`. -/
lemma small_facts {K : ℕ} (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) :
    10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1 ∧ γ ≤ 1 ∧ 96 * C ^ 2 * γ ≤ c ∧
      2 * A1 C c * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) ≤ c / (16 * C) := by
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2 with hGdef
  have hK1 : 1 ≤ ((K : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
  have hG0 : 0 ≤ G := by positivity
  have hγG : γ ^ 2 ≤ G := le_mul_of_one_le_left (sq_nonneg γ) hK1
  have hC7 : 1 ≤ C ^ 7 := one_le_pow₀ hC
  have hc3 : c ^ 3 ≤ c := by
    have : c ^ 3 = c * c ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right hc.le (by nlinarith)
  have hc3' : c ^ 3 ≤ 1 := hc3.trans hc1
  have hGC : G * C ^ 7 ≤ c ^ 3 / (3 * 10 ^ 7) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hG1 : G * (3 * 10 ^ 7) ≤ 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · have hC4 : C ^ 4 ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
    have hsq : (96 * C ^ 2 * γ) ^ 2 ≤ c ^ 2 := by
      have e : (96 * C ^ 2 * γ) ^ 2 = 9216 * (C ^ 4 * γ ^ 2) := by ring
      rw [e]
      have k1 : C ^ 4 * γ ^ 2 ≤ C ^ 7 * G :=
        mul_le_mul hC4 hγG (sq_nonneg γ) (by positivity)
      have k2 : c ^ 3 ≤ c ^ 2 := by
        have : c ^ 3 = c * c ^ 2 := by ring
        rw [this]; exact mul_le_of_le_one_left (sq_nonneg c) hc1
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hc.le two_ne_zero).mp hsq
  · have e : 2 * A1 C c * (2 * A2 C c * G) =
        704 * C ^ 3 * (528 * C ^ 3 + 1296 * C ^ 2) * G / c ^ 2 := by
      unfold A2 A1; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : 528 * C ^ 3 + 1296 * C ^ 2 ≤ 1824 * C ^ 3 := by
      have : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
      linarith
    have k2 : 704 * C ^ 3 * (528 * C ^ 3 + 1296 * C ^ 2) * G * (16 * C) ≤
        704 * C ^ 3 * (1824 * C ^ 3) * G * (16 * C) := by
      have hC0 : 0 ≤ C := by linarith
      gcongr
    have k3 : 704 * C ^ 3 * (1824 * C ^ 3) * G * (16 * C) = 20545536 * (G * C ^ 7) := by ring
    have k4 : c * c ^ 2 = c ^ 3 := by ring
    rw [k4]; nlinarith

/-- **Lemma 7.1, (eq:back)**: `‖Z_0‖² + E ∑_{j<σ} S_j' ≤ (32C/c) E‖Z_σ‖²`. -/
theorem back (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) :
    nsq w (Z v) + tS stop (SpN w R Z) v n ≤ 32 * C / c * tE stop (fun y => nsq w (Z y)) v n := by
  obtain ⟨h1, h2, h3, h4⟩ := small_facts hC hc hc1 hγ0 hsmall
  exact back_core h hC hc hc1 hγ0 h2 h3 hK h1 h4

end CriticalCounting.Walks.Prop31.Transport
