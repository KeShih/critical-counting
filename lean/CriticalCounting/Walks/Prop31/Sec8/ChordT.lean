import CriticalCounting.Walks.Prop31.Sec8.Chord
import CriticalCounting.Walks.Prop31.Sec8.Iface

/-!
# Sec8/ChordT: chord transport and the individual bound (B3 S8.7 (car), S8.8, S8.12)

Lane L8. Paper (§8, tex 629 and proof of Lemma 8.1, tex 645):

> Conditions (eq:row)–(eq:car) hold with `B² = B_0² + J`, by the analytic observation with offsets
> `y_i - y_*, y'_i - y_*, J`. At a common fixed failure one may simply stop with zero. The
> constants in (eq:back) are fixed.
>
> For a single index stop at `z_j`, fixed failure, or the auxiliary cutoff. The chance of reaching
> `z_j` is at most `h_j`. Terminal operators are bounded by (eq:trial). Hence (eq:back) bounds each
> individual summand by `C‖u‖²` without the partition assumption.

Setting C as in `Chord.lean`. The seminorm at row `p` is the **sum of the norms of all input
errors** (both signs): `D_p(u) = Σ_± (Σ_i (‖(ỹ^±_i - y_i)u‖ + ‖(ỹ'^±_i - y'_i)u‖) + ‖(J̃^± - J)u‖)`
(`chordD`). It dominates the root-sum-of-squares seminorm of B3 S8.7 and is dominated by
`√(2(2d+1))` times it, so the analytic observation (whose hypothesis (A4) is a lower bound on `D`)
applies to it.

Main statements:
* `chord_car` (**S8.7 (car)**): `E_q Σ_p D_p(u)² ≤ (2(2d+1))² (dβ² + γ_J²) ‖u‖²` from every node,
  given `TrialSub` for both angle systems (`β`) and for the mask (`γ_J`);
* `chord_THyp`: the chord rows satisfy all hypotheses of Lemma 7.1 (`THyp`), with
  `C = max(C_ch, C_p)`, `c = c_ch`, given the analytic-observation output `PertHyp` (constant
  `C_p`) at every nonstopped row;
* `chord_transport` (**S8.8**): `‖Z_v‖² + E Σ S' ≤ C'_ch E ‖Z_σ‖²`, `C'_ch = 32 C / c_ch`;
* `Zc_nsq_le` (terminal operators): `‖Z_q‖² ≤ (2+2β)² ‖u‖²`, and `Z_q = 0` where the two angle
  symbols agree (common fixed failure, dead child);
* `individual_bound` (**S8.12**, abstract form): `‖Z_v‖² ≤ C'_ch (2+2β)² ‖u‖² · P(nonzero stop)`.

The probability of a nonzero stop (`≤ h_j + e^{-10L⁴}` for the single-deletion comparison) is
the concrete hitting-probability bound S8.13(a) + I-51(b); it is kept as the expectation
`tE stop 𝟙[Y¹ ≠ Y²]` here.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Index set of the input errors of a chord row. -/
abbrev ErrIx (d : ℕ) := Bool × Option (Fin d × Bool)

/-- The input-error operators of a chord row at `p`. -/
def chordErr (Λ : LiftSys ι w) (P : CmpData d ι) (p : Word d) : ErrIx d → Op ι
  | (σ, none) => Λ.err σ (P.J p)
  | (σ, some (i, false)) => Λ.err σ (P.Y1 (p ++ [i]))
  | (σ, some (i, true)) => Λ.err σ (P.Y2 (p ++ [i]))

/-- The chord seminorm `D_p` (sum of the norms of all input errors). -/
def chordD (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι) (p : Word d) :
    Seminorm ℂ (ι → ℂ) :=
  sumSN hw univ (chordErr Λ P p)

/-- The chord rows with their seminorm. -/
def chordR (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (P : CmpData d ι) (p : Word d) :
    Row d ι :=
  chordRow Λ s P (chordD hw Λ P p) p

lemma card_ErrIx : Fintype.card (ErrIx d) = 2 * (2 * d + 1) := by
  simp [ErrIx, Fintype.card_prod, Fintype.card_option]; ring

/-- **S8.7 (car)** for the chord rows. -/
theorem chord_car (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (P : CmpData d ι) {β γJ : ℝ} (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β)
    (hJ : TrialSub Λ P.J γJ) (q : Word d) (n : ℕ) (u : ι → ℂ) :
    tS P.stop (fun y => (chordR hw Λ s P y).D u ^ 2) q n ≤
      (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) * nsq w u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K : ℝ := 2 * (2 * (d : ℝ) + 1)
  have hcard : ((univ : Finset (ErrIx d)).card : ℝ) = K := by
    rw [card_univ, card_ErrIx]; push_cast; ring
  have hu := nsq_nonneg hw u
  -- each error term
  have hterm : ∀ k : ErrIx d,
      tS P.stop (fun y => nsq w (chordErr Λ P y k u)) q n ≤ (d * β ^ 2 + γJ ^ 2) * nsq w u := by
    intro k
    have hgn : ∀ (Y : Word d → ι → ℝ) (σ : Bool) (y : Word d), 0 ≤ nsq w (Λ.err σ (Y y) u) :=
      fun _ _ _ => nsq_nonneg hw _
    rcases k with ⟨σ, _ | ⟨i, _ | _⟩⟩
    · have := (tS_le_of_le_stop (fun _ => false) (stop' := P.stop) (by simp)
        (fun y => hgn P.J σ y) q n).trans (hJ σ q n u)
      simp only [chordErr]
      nlinarith [mul_nonneg (mul_nonneg hd0.le (sq_nonneg β)) hu]
    · have a := tS_child_le hd P.stop (fun y => hgn P.Y1 σ y) i q n
      have b := mul_le_mul_of_nonneg_left (h1 σ q (n + 1) u) hd0.le
      simp only [chordErr]
      nlinarith [sq_nonneg γJ]
    · have a := tS_child_le hd P.stop (fun y => hgn P.Y2 σ y) i q n
      have b := mul_le_mul_of_nonneg_left (h2 σ q (n + 1) u) hd0.le
      simp only [chordErr]
      nlinarith [sq_nonneg γJ]
  calc tS P.stop (fun y => (chordR hw Λ s P y).D u ^ 2) q n
      ≤ tS P.stop (fun y => K * ∑ k, nsq w (chordErr Λ P y k u)) q n := by
        refine tS_mono _ fun x _ _ => ?_
        have := sumSN_sq_le hw univ (chordErr Λ P (q ++ x)) u
        rw [hcard] at this
        exact this
    _ = K * ∑ k, tS P.stop (fun y => nsq w (chordErr Λ P y k u)) q n := by
        rw [tS_mul_left, tS_sum]
    _ ≤ K * ∑ _k : ErrIx d, (d * β ^ 2 + γJ ^ 2) * nsq w u := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hterm k) (by positivity)
    _ = K ^ 2 * (d * β ^ 2 + γJ ^ 2) * nsq w u := by
        rw [sum_const, card_univ, card_ErrIx, nsmul_eq_mul]
        simp only [K]; push_cast; ring

/-- The chord rows satisfy the hypotheses of Lemma 7.1. -/
theorem chord_THyp (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ}
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (u : ι → ℂ) (v : Word d) (n : ℕ) :
    THyp w (max (CCh d) Cp) (cCh d) γ P.stop (chordR hw Λ s P) (Zc Λ s P u) v n where
  w_nonneg := hw
  recur x _ hs := by
    rw [chord_rec hd Λ s H u hs]
    congr 1; funext i
    simp only [chordR, chordRow_op]
  row x _ hs := by
    have hp := (hAO _ hs).mono hw (le_max_right (CCh d) Cp) hγ0
    exact {
      K_nonneg := fun i y => chord_K_nonneg hd H _ i y
      B_nonneg := fun y => Real.sqrt_nonneg _
      row1 := fun y => chord_row1 hd H _ y
      row2 := fun i y => (chord_row2 hd H _ i y).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))
      adj := fun i u z => chord_adj Λ s _ _ i u z
      pert1 := hp.pert1
      pert2 := hp.pert2 }
  car x _ u' := (chord_car hd hw Λ s P h1 h2 hJ _ _ u').trans
    (mul_le_mul_of_nonneg_right hγ (nsq_nonneg hw u'))

/-- The constant `C'_ch = 32 max(C_ch, C_p)/c_ch` of the chord transport. -/
def CprCh (d : ℕ) (Cp : ℝ) : ℝ := 32 * max (CCh d) Cp / cCh d

/-- **S8.8 (chord transport).** -/
theorem chord_transport (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ}
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (u : ι → ℂ) (v : Word d) :
    nsq w (Zc Λ s P u v) + tS P.stop (SpN w (chordR hw Λ s P) (Zc Λ s P u)) v n
      ≤ CprCh d Cp * tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n := by
  haveI : NeZero d := ⟨by omega⟩
  exact back' (chord_THyp hd hw Λ s H h1 h2 hJ hAO hγ0 hγ u v n)
    ((one_le_CCh hd).trans (le_max_left _ _)) (cCh_pos hd) cCh_le_one hγ0 hsmall

/-! ### Terminal values and the individual bound -/

lemma Zc_eq_zero_of_eq (Λ : LiftSys ι w) (s : Bool) {P : CmpData d ι} (u : ι → ℂ) {q : Word d}
    (h : P.Y1 q = P.Y2 q) : Zc Λ s P u q = 0 := by
  simp [Zc, h]

/-- Terminal operators are bounded: `‖Z_q‖² ≤ (2+2β)² ‖u‖²`. -/
theorem Zc_nsq_le (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) {P : CmpData d ι}
    (H : CmpHyp P) {β : ℝ} (hβ : 0 ≤ β) (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β)
    (u : ι → ℂ) (q : Word d) :
    nsq w (Zc Λ s P u q) ≤ (2 + 2 * β) ^ 2 * nsq w u := by
  have e : (Λ.Lr s (P.Y2 q) - Λ.Lr s (P.Y1 q)) u =
      dg (P.Y2 q - P.Y1 q) u + (Λ.err s (P.Y2 q) u - Λ.err s (P.Y1 q) u) := by
    rw [LinearMap.sub_apply, Λ.Lr_eq, Λ.Lr_eq, dg_sub_left]; abel
  have hdg : nrm w (dg (P.Y2 q - P.Y1 q) u) ≤ 2 * nrm w u := by
    have := nrm_dg_le hw (k := P.Y2 q - P.Y1 q) (m := 2) (fun x => by
      have a := H.box1 q x; have b := H.box2 q x
      simp only [Pi.sub_apply]; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]) u
    unfold nrm
    rw [show 2 * √(nsq w u) = √(2 ^ 2 * nsq w u) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt this
  have he1 := TrialSub.nrm_le hw hβ h1 s q u
  have he2 := TrialSub.nrm_le hw hβ h2 s q u
  have hz : nrm w (Zc Λ s P u q) ≤ (2 + 2 * β) * nrm w u := by
    unfold Zc
    rw [nrm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, e]
    calc nrm w (dg (P.Y2 q - P.Y1 q) u + (Λ.err s (P.Y2 q) u - Λ.err s (P.Y1 q) u))
        ≤ nrm w (dg (P.Y2 q - P.Y1 q) u) + (nrm w (Λ.err s (P.Y2 q) u) +
            nrm w (Λ.err s (P.Y1 q) u)) :=
          (nrm_add_le hw _ _).trans (add_le_add le_rfl (nrm_sub_le hw _ _))
      _ ≤ _ := by linarith
  have := nsq_le_of_nrm_le hw hz
  rwa [mul_pow, nrm_sq hw] at this

open Classical in
/-- The indicator of a nonzero stop: the two angle symbols differ. -/
def nzStop (P : CmpData d ι) (q : Word d) : ℝ := if P.Y1 q = P.Y2 q then 0 else 1

/-- **S8.12 (individual bound), abstract form.**
`‖Z_v‖² ≤ C'_ch (2+2β)² ‖u‖² · P(nonzero stop)`. -/
theorem individual_bound (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (u : ι → ℂ) (v : Word d) :
    nsq w (Zc Λ s P u v) ≤
      CprCh d Cp * (2 + 2 * β) ^ 2 * nsq w u * tE P.stop (nzStop P) v n := by
  have hT := chord_transport hd hw Λ s H h1 h2 hJ hAO hγ0 hγ n hsmall u v
  have hS : 0 ≤ tS P.stop (SpN w (chordR hw Λ s P) (Zc Λ s P u)) v n := by
    refine tS_nonneg' _ (fun y => ?_) _ _
    exact add_nonneg (add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _)
      (Nat.cast_nonneg _)) (nsq_nonneg hw _)) (sq_nonneg _)
  have hE : tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n ≤
      tE P.stop (fun y => (2 + 2 * β) ^ 2 * nsq w u * nzStop P y) v n := by
    refine tE_mono _ fun x _ _ => ?_
    unfold nzStop
    split_ifs with h
    · rw [Zc_eq_zero_of_eq Λ s u h, nsq_zero, mul_zero]
    · rw [mul_one]; exact Zc_nsq_le hw Λ s H hβ h1 h2 u _
  rw [tE_mul_left] at hE
  have hC : 0 ≤ CprCh d Cp := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
    positivity
  calc nsq w (Zc Λ s P u v) ≤ CprCh d Cp * tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n :=
        (le_add_of_nonneg_right hS).trans hT
    _ ≤ CprCh d Cp * ((2 + 2 * β) ^ 2 * nsq w u * tE P.stop (nzStop P) v n) :=
        mul_le_mul_of_nonneg_left hE hC
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Sec8
