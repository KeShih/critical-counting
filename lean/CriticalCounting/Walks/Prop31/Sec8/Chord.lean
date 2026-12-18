import CriticalCounting.Walks.Prop31.Sec8.Factors
import CriticalCounting.Walks.Prop31.Sec8.Ops
import Mathlib.Tactic.Module

/-!
# Sec8/Chord: the exact chord recursion and the chord rows (B3 S8.5, S8.7 (row))

Lane L8. Paper (§8, "Comparing two recursions", tex 627–629):

> Until the two fixed deletion rules disagree, let `J` indicate that the varying vacancies `U`
> block the parent, and write `f = 1 - J²` so the derivative in the mask vanishes at zero. The
> signed difference `Z = (-1)^{depth}(Ỹ' - Ỹ)u` satisfies the backward recursion with lifted
> coefficients `\widetilde{f b_i}`. Conditions (eq:row)–(eq:car) hold with `B² = B_0² + J`, by
> the analytic observation with offsets `y_i - y_*, y'_i - y_*, J`. At a common fixed failure one
> may simply stop with zero.

**Setting C, abstractly** (`CmpData`, `CmpHyp`). Rows are words `p : Word d = List (Fin d)`
(L4's tree). For two fixed priors the diagonal angles are `Y1 p, Y2 p : ι → ℝ` (zero off the
prefix tree and at masked rows), the mask is `J p : ι → ℝ` (`{0,1}`-valued), and `stop` is the
comparison stopping rule. At every nonstopped row both angles obey the Gibbs recursion (1.1)
`Y p = (1 - J p) F(Y (p·1), …, Y (p·d))` with the *same* `J` (B3 (1.1), S8.5). Angles lie in
`[0,2]`.

Main statements:
* `Kch P p i = (1 - J²) b_i(y, y')` (chord coefficient), `chord_symbol` (pointwise identity);
* `chord_rec` (**S8.5**): `Z_p = E_i \widetilde{K^{ch}_i} Z_{p i}` at every nonstopped row, for
  `Z_p = (-1)^{|p|} (Ỹ²_p - Ỹ¹_p) u` and either sign of lift;
* `chordRow` (the L4 `Row` with `A_i = K̃_i - K_i`, `A_i^* = K̃^{∓}_i - K_i`, `B² = B_0² + J`);
* `chord_row1`, `chord_row2`, `chord_K_nonneg` (**S8.7 (row)**) with fixed constants
  `cCh d = min(c', 1/9)`, `CCh d = C_1 + 4d³ + 2`; `chord_adj`.

The (pert) part of S8.7 is the analytic observation (cross-lane, `PertHyp`, see `ChordT.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Setting C data: two angle systems with a common mask and a stopping rule. -/
structure CmpData (d : ℕ) (ι : Type*) where
  Y1 : Word d → ι → ℝ
  Y2 : Word d → ι → ℝ
  J : Word d → ι → ℝ
  stop : Word d → Bool

namespace CmpData

variable (P : CmpData d ι)

/-- Child tuple of the first system at row `p`, atom `x`. -/
def ch1 (p : Word d) (x : ι) : Fin d → ℝ := fun i => P.Y1 (p ++ [i]) x
/-- Child tuple of the second system. -/
def ch2 (p : Word d) (x : ι) : Fin d → ℝ := fun i => P.Y2 (p ++ [i]) x

/-- The chord coefficient `K^{ch}_i = (1 - J²) b_i(y, y')`. -/
def Kch (p : Word d) (i : Fin d) : ι → ℝ :=
  fun x => (1 - P.J p x ^ 2) * secant (P.ch1 p x) (P.ch2 p x) i

/-- `B² = B_0²(y,y') + J`. -/
def Bch (p : Word d) : ι → ℝ := fun x => √(B0sq (P.ch1 p x) (P.ch2 p x) + P.J p x)

end CmpData

/-- Hypotheses of Setting C: the Gibbs recursion (1.1) for both systems at nonstopped rows,
`J ∈ {0,1}`, angles in `[0,2]`. -/
structure CmpHyp (P : CmpData d ι) : Prop where
  rec1 : ∀ p, P.stop p = false → ∀ x, P.Y1 p x = (1 - P.J p x) * angF (lamC d) (P.ch1 p x)
  rec2 : ∀ p, P.stop p = false → ∀ x, P.Y2 p x = (1 - P.J p x) * angF (lamC d) (P.ch2 p x)
  J01 : ∀ p x, P.J p x = 0 ∨ P.J p x = 1
  box1 : ∀ p x, P.Y1 p x ∈ Set.Icc (0 : ℝ) 2
  box2 : ∀ p x, P.Y2 p x ∈ Set.Icc (0 : ℝ) 2

variable {P : CmpData d ι}

lemma CmpHyp.ch1_box (H : CmpHyp P) (p : Word d) (x : ι) : Box (P.ch1 p x) :=
  fun _ => H.box1 _ x

lemma CmpHyp.ch2_box (H : CmpHyp P) (p : Word d) (x : ι) : Box (P.ch2 p x) :=
  fun _ => H.box2 _ x

lemma CmpHyp.J_sq (H : CmpHyp P) (p : Word d) (x : ι) : P.J p x ^ 2 = P.J p x := by
  rcases H.J01 p x with h | h <;> (rw [h]; norm_num)

lemma CmpHyp.J_nonneg (H : CmpHyp P) (p : Word d) (x : ι) : 0 ≤ P.J p x := by
  rcases H.J01 p x with h | h <;> rw [h] <;> norm_num

/-- The pointwise identity behind S8.5:
`Y²_p - Y¹_p = Σ_i d⁻¹ K^{ch}_i (Y¹_{pi} - Y²_{pi})`. -/
theorem chord_symbol (hd : 2 ≤ d) (H : CmpHyp P) {p : Word d} (hp : P.stop p = false) (x : ι) :
    P.Y2 p x - P.Y1 p x =
      ∑ i, (d : ℝ)⁻¹ * P.Kch p i x * (P.Y1 (p ++ [i]) x - P.Y2 (p ++ [i]) x) := by
  rw [H.rec2 p hp x, H.rec1 p hp x, ← mul_sub, core_eq hd]
  unfold core slotAvg diff
  have hJ : 1 - P.J p x ^ 2 = 1 - P.J p x := by rw [H.J_sq]
  have e : ∀ i, (d : ℝ)⁻¹ * P.Kch p i x * (P.Y1 (p ++ [i]) x - P.Y2 (p ++ [i]) x) =
      (-((1 - P.J p x) * (d : ℝ)⁻¹)) *
        (secant (P.ch1 p x) (P.ch2 p x) i * (P.ch2 p x i - P.ch1 p x i)) := by
    intro i; unfold CmpData.Kch; rw [hJ]; simp only [CmpData.ch1, CmpData.ch2]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum]
  ring

/-- The lifted signed difference `Z_p = (-1)^{|p|} (Ỹ²_p - Ỹ¹_p) u`. -/
def Zc {w : ι → ℝ} (Λ : LiftSys ι w) (s : Bool) (P : CmpData d ι) (u : ι → ℂ) (p : Word d) :
    ι → ℂ :=
  ((-1 : ℂ) ^ p.length) • (Λ.Lr s (P.Y2 p) - Λ.Lr s (P.Y1 p)) u

/-- **S8.5 (exact chord recursion).** At every nonstopped row,
`Z_p = E_i \widetilde{K^{ch}_i} Z_{pi}`. -/
theorem chord_rec (hd : 2 ≤ d) {w : ι → ℝ} (Λ : LiftSys ι w) (s : Bool) (H : CmpHyp P)
    (u : ι → ℂ) {p : Word d} (hp : P.stop p = false) :
    Zc Λ s P u p = vavg (fun i => Λ.Lr s (P.Kch p i) (Zc Λ s P u (p ++ [i]))) := by
  -- symbol identity
  have hsym : cx (P.Y2 p) - cx (P.Y1 p) =
      ∑ i, (fun x => ((d : ℂ)⁻¹) * cx (P.Kch p i) x) *
        (cx (P.Y1 (p ++ [i])) - cx (P.Y2 (p ++ [i]))) := by
    funext x
    have h := chord_symbol hd H hp x
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, cx]
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at h' ⊢
    exact h'
  have hop : Λ.Lr s (P.Y2 p) - Λ.Lr s (P.Y1 p) =
      ∑ i, ((d : ℂ)⁻¹ • Λ.Lr s (P.Kch p i)) ∘ₗ
        (Λ.Lr s (P.Y1 (p ++ [i])) - Λ.Lr s (P.Y2 (p ++ [i]))) := by
    unfold LiftSys.Lr
    rw [← Λ.map_sub, hsym, Λ.map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Λ.map_mul, Λ.map_smul_const, Λ.map_sub]
  unfold Zc vavg
  rw [hop]
  rw [LinearMap.sum_apply, smul_sum, smul_sum]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, List.length_append,
    List.length_singleton, pow_succ]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.sub_apply, map_sub]
  module

/-! ### The chord rows -/

/-- The L4 row of the chord comparison at row `p` (given a seminorm `D`). -/
def chordRow {w : ι → ℝ} (Λ : LiftSys ι w) (s : Bool) (P : CmpData d ι)
    (D : Seminorm ℂ (ι → ℂ)) (p : Word d) : Row d ι where
  K := P.Kch p
  A := fun i => Λ.err s (P.Kch p i)
  As := fun i => Λ.err (!s) (P.Kch p i)
  B := P.Bch p
  D := D

lemma chordRow_op {w : ι → ℝ} (Λ : LiftSys ι w) (s : Bool) (D : Seminorm ℂ (ι → ℂ))
    (p : Word d) (i : Fin d) (u : ι → ℂ) :
    (chordRow Λ s P D p).op i u = Λ.Lr s (P.Kch p i) u := by
  simp [Row.op, chordRow, LiftSys.Lr_eq]

/-- `c_ch = min(c', 1/9)`. -/
def cCh (d : ℕ) : ℝ := min (cP d) (1 / 9)
/-- `C_ch = C_1 + 4d³ + 2`. -/
def CCh (d : ℕ) : ℝ := C1 d + 4 * (d : ℝ) ^ 3 + 2

lemma cCh_pos (hd : 2 ≤ d) : 0 < cCh d := lt_min (cP_pos hd) (by norm_num)
lemma cCh_le_one : cCh d ≤ 1 := (min_le_right _ _).trans (by norm_num)
lemma one_le_CCh (hd : 2 ≤ d) : 1 ≤ CCh d := by
  unfold CCh; have := C1_pos hd; have := d_pos hd; nlinarith [pow_pos (d_pos hd) 3]

lemma Bch_sq (H : CmpHyp P) (p : Word d) (x : ι) :
    P.Bch p x ^ 2 = B0sq (P.ch1 p x) (P.ch2 p x) + P.J p x :=
  sq_sqrt (add_nonneg (B0sq_nonneg _ _) (H.J_nonneg p x))

lemma Kch_eq_of_J0 {p : Word d} {x : ι} (h : P.J p x = 0) (i : Fin d) :
    P.Kch p i x = secant (P.ch1 p x) (P.ch2 p x) i := by
  simp [CmpData.Kch, h]

lemma Kch_eq_of_J1 {p : Word d} {x : ι} (h : P.J p x = 1) (i : Fin d) : P.Kch p i x = 0 := by
  simp [CmpData.Kch, h]

/-- S8.7: `K^{ch}_i ≥ 0`. -/
lemma chord_K_nonneg (hd : 2 ≤ d) (H : CmpHyp P) (p : Word d) (i : Fin d) (x : ι) :
    0 ≤ P.Kch p i x := by
  rcases H.J01 p x with h | h
  · rw [Kch_eq_of_J0 h]; exact secant_nonneg hd (H.ch1_box p x) (H.ch2_box p x) i
  · rw [Kch_eq_of_J1 h]

/-- S8.7 (row), first inequality: `E_i K_i² ≤ 1 - c_ch B²`. -/
lemma chord_row1 (hd : 2 ≤ d) (H : CmpHyp P) (p : Word d) (x : ι) :
    (∑ i, P.Kch p i x ^ 2) / d ≤ 1 - cCh d * P.Bch p x ^ 2 := by
  rw [Bch_sq H]
  have hB := B0sq_nonneg (P.ch1 p x) (P.ch2 p x)
  have hB8 := B0sq_le_eight hd (H.ch1_box p x) (H.ch2_box p x)
  rcases H.J01 p x with h | h
  · simp only [Kch_eq_of_J0 h, h, add_zero]
    have h1 := secant_ms_le hd (H.ch1_box p x) (H.ch2_box p x)
    unfold slotAvg at h1
    have : cCh d * B0sq (P.ch1 p x) (P.ch2 p x) ≤ cP d * B0sq (P.ch1 p x) (P.ch2 p x) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hB
    linarith
  · simp only [Kch_eq_of_J1 h, h]
    have hc : cCh d ≤ 1 / 9 := min_le_right _ _
    have hc0 := (cCh_pos hd).le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      zero_div, sub_nonneg]
    nlinarith

/-- S8.7 (row), second inequality: `(1 - K̄) + (1 - K_i)² ≤ C_ch B²`. -/
lemma chord_row2 (hd : 2 ≤ d) (H : CmpHyp P) (p : Word d) (i : Fin d) (x : ι) :
    (1 - (∑ j, P.Kch p j x) / d) + (1 - P.Kch p i x) ^ 2 ≤ CCh d * P.Bch p x ^ 2 := by
  rw [Bch_sq H]
  have hB := B0sq_nonneg (P.ch1 p x) (P.ch2 p x)
  have hd0 := d_pos hd
  rcases H.J01 p x with h | h
  · simp only [Kch_eq_of_J0 h, h, add_zero]
    set b := secant (P.ch1 p x) (P.ch2 p x)
    have h1 := (mean_secant_bounds hd (P.ch1 p x) (P.ch2 p x)).2
    have h2 := secant_dev_le hd (P.ch1 p x) (P.ch2 p x)
    have h3 : (1 - b i) ^ 2 ≤ (d : ℝ) * slotAvg (fun j => (b j - 1) ^ 2) := by
      unfold slotAvg
      rw [mul_div_cancel₀ _ hd0.ne']
      have := single_le_sum (f := fun j => (b j - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      simpa [sq, sub_mul, mul_sub, mul_comm] using
        (show (1 - b i) ^ 2 ≤ ∑ j, (b j - 1) ^ 2 by
          calc (1 - b i) ^ 2 = (b i - 1) ^ 2 := by ring
            _ ≤ _ := this)
    have h4 : (d : ℝ) * slotAvg (fun j => (b j - 1) ^ 2) ≤
        4 * (d : ℝ) ^ 3 * B0sq (P.ch1 p x) (P.ch2 p x) := by
      calc (d : ℝ) * slotAvg (fun j => (b j - 1) ^ 2) ≤
            (d : ℝ) * (4 * (d : ℝ) ^ 2 * B0sq (P.ch1 p x) (P.ch2 p x)) :=
            mul_le_mul_of_nonneg_left h2 hd0.le
        _ = _ := by ring
    have h5 : (1 - (∑ j, b j) / d) = 1 - slotAvg b := rfl
    rw [h5]
    unfold CCh
    nlinarith
  · simp only [Kch_eq_of_J1 h, h, sum_const_zero, zero_div, sub_zero]
    unfold CCh
    have := C1_pos hd
    nlinarith [pow_pos hd0 3]

/-- The adjoint relation of the chord rows (I-Lift(b)). -/
lemma chord_adj {w : ι → ℝ} (Λ : LiftSys ι w) (s : Bool) (D : Seminorm ℂ (ι → ℂ))
    (p : Word d) (i : Fin d) (u z : ι → ℂ) :
    ip w ((chordRow Λ s P D p).A i u) z = ip w u ((chordRow Λ s P D p).As i z) :=
  Λ.err_adj s _ u z

end CriticalCounting.Walks.Prop31.Sec8
