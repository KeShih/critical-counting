import CriticalCounting.Walks.Prop31.WordA.CancelCtx
import CriticalCounting.Walks.Prop31.Glue.LiftL6

/-!
# Walks Prop 3.1, lane L16: `b'² ≤ C S'` for the row of Lemma 7.1 (consumer bridge for `ExtHyps.RB`)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):
`b'_t = √S'_t` with `S'` from Lemma 7.1.

L16's node functional `bpN` (see `CancelCtx.lean`) is bounded by Lemma 7.1's
`S' = E_k‖Z_k − Z‖² + ‖BZ‖² + D(Z)²` (L4's `Sp`, on L4's weighted model `w = piW ρ s`,
`Z = ±res(W̃u)`, `Z_k = ∓res(W̃_k u)`) for any row whose diagonal `B` dominates the node's and the
children's offsets pointwise (`|X| ≤ C_X B`, `|X_k| ≤ C_X B`; for B4's `B² = E_k|X_k|² + J` this is
`C_X = √(2d)` for the children and, for the node itself, B4.0.4 + the Gibbs recursion) and whose
seminorm dominates the node's and the children's input errors on `Z`.

## Main statement
* **`bpN_sq_le`**: `b'² ≤ max(1, (d+1)C_X²) · (E_k ‖W̃u + W̃_k u‖² + ‖B W̃u‖² + D²)` with
  `‖·‖² = nrm2 = nsq (piW ρ s) ∘ res` (L12's `nrm2_eq`), given the two dominations.

## Deviations
None (an interface lemma; the dominations are the consumer's row data).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Word CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma nrm_sq_eq {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (f : Asg Ω → ℂ) :
    nrm ρ s f ^ 2 = nsq (piW ρ s) (res s f) := by
  rw [Word.nrm, Real.sq_sqrt (nrm2_nonneg hρ s f), nrm2_eq hρ]

/-- `‖|X| W‖² ≤ C_X² ‖B W‖²` from the pointwise domination `|X| ≤ C_X B` on `𝒜_s`. -/
lemma nrm_mulF_sq_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (f : Asg Ω → ℂ)
    (W : Asg Ω → ℂ) (B : AsgS Ω s → ℝ) {CX : ℝ} (h : ∀ a : AsgS Ω s, ‖f a.1‖ ≤ CX * B a)
    (hB : ∀ a, 0 ≤ B a) :
    nrm ρ s (mulF f W) ^ 2 ≤ CX ^ 2 * nsq (piW ρ s) (dg B (res s W)) := by
  rw [nrm_sq_eq hρ, nsq, nsq, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hw := (piW_pos hρ s a).le
  simp only [res, mulF, dg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB a)]
  have h1 : ‖f a.1‖ ^ 2 ≤ (CX * B a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h a) 2
  have h2 : (‖f a.1‖ * ‖W a.1‖) ^ 2 ≤ (CX * B a * ‖W a.1‖) ^ 2 := by
    rw [mul_pow, mul_pow (CX * B a)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  calc piW ρ s a * (‖f a.1‖ * ‖W a.1‖) ^ 2 ≤ piW ρ s a * (CX * B a * ‖W a.1‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hw
    _ = CX ^ 2 * (piW ρ s a * (B a * ‖W a.1‖) ^ 2) := by ring

/-- **`b'² ≤ C S'`** for a row with `|X| ≤ C_X B`, `|X_k| ≤ C_X B` and `D` dominating the errors. -/
theorem bpN_sq_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (α : ℝ) (sg : Sgn)
    (κ₀ b : ℝ) (u : Asg Ω → ℂ) (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d))
    (B : AsgS Ω s → ℝ) (hB : ∀ a, 0 ≤ B a) {CX : ℝ}
    (hXp : ∀ a : AsgS Ω s, ‖axF G d v Wf (β.map Prod.fst) a.1‖ ≤ CX * B a)
    (hXc : ∀ k (a : AsgS Ω s), ‖axF G d v (chF P Wf β k) (slotNbO P β k) a.1‖ ≤ CX * B a)
    {Dv : ℝ}
    (hD : errN ρ α s sg (ang0F G d Wf (β.map Prod.fst))
          (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) ^ 2 +
        errN ρ α s sg (ang1F G d v Wf (β.map Prod.fst))
          (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) ^ 2 +
        ∑ k, (errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k))
          (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) ^ 2 +
          errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k))
          (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) ^ 2) ≤ Dv ^ 2) :
    bpN P ρ α s sg κ₀ b u v Wf β ^ 2 ≤ max 1 ((d + 1) * CX ^ 2) *
      ((∑ k, nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u +
          lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k) (slotNbO P β k)) u) ^ 2) / d +
        nsq (piW ρ s) (dg B (res s (lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u))) +
        Dv ^ 2) := by
  set W0 := lift ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u
  set T1 := (∑ k, nrm ρ s (W0 + lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k)
    (slotNbO P β k)) u) ^ 2) / d
  set Bn := nsq (piW ρ s) (dg B (res s W0))
  have hT1 : 0 ≤ T1 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hBn : 0 ≤ Bn := nsq_nonneg (fun a => (piW_pos hρ s a).le) _
  have hp := nrm_mulF_sq_le hρ s _ W0 B hXp hB
  have hc : ∑ k, nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 ≤
      d * (CX ^ 2 * Bn) := by
    calc _ ≤ ∑ _k : Fin d, CX ^ 2 * Bn := sum_le_sum fun k _ =>
          nrm_mulF_sq_le hρ s _ W0 B (hXc k) hB
      _ = d * (CX ^ 2 * Bn) := by simp
  have hb2 : bpN P ρ α s sg κ₀ b u v Wf β ^ 2 = T1 +
      nrm ρ s (mulF (axF G d v Wf (β.map Prod.fst)) W0) ^ 2 +
      ∑ k, nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 +
      errN ρ α s sg (ang0F G d Wf (β.map Prod.fst)) W0 ^ 2 +
      errN ρ α s sg (ang1F G d v Wf (β.map Prod.fst)) W0 ^ 2 +
      ∑ k, (errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 +
        errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k)) W0 ^ 2) := by
    unfold bpN
    rw [Real.sq_sqrt (by positivity)]
  rw [hb2]
  have hm1 : (1 : ℝ) ≤ max 1 ((d + 1) * CX ^ 2) := le_max_left _ _
  have hm2 : (d + 1) * CX ^ 2 ≤ max 1 ((d + 1) * CX ^ 2) := le_max_right _ _
  have hD0 : 0 ≤ Dv ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg CX]

end CriticalCounting.Walks.Prop31.WordA
