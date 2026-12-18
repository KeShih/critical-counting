import CriticalCounting.Walks.Prop31.Sec8.Lemma81b

/-!
# Sec8/SecD: the two factors built from a reference angle system (B3 S8.17–S8.21 data)

Lane L8. Paper (§8, "Two factors", tex 657–676): "For a group of targets choose a reference tuple
`z` and use the same first factor `K_i^* = K_i(π a(z))` for the group. The second factor is
`f b_i/K_i^*`. … For the second, write the denominator as `K_i(v+w)`, with `w` centered, initially
zero and replaced by (eq:offset) `\widetilde{π a(z)} - \widetilde{π b}` in the lifted formula."

Shared data definitions (used by the stage, transverse and analytic files):
* `refCh Yr y x` — reference children tuple `z_i = Yr (y·i) x` of a reference angle system `Yr`
  (in Lemma 8.1, `Yr` is the stage reference of the target at the row; a function of the node);
* `KstS Yr y i = K_i(π a(z))` — first factor; `QS P Yr y i = K^{ch}_i / K^*_i` — second factor;
  `KstS_mul_QS` (S8.19 factorization `K^{ch} = K^* Q`, given `Yr ∈ [0,2]`);
* `wS P Yr y i = (π a(z) - π b(y,y'))_i` — the offset symbol (eq:offset), centred;
* `SecIx`, `secErr`, `secD` — the second-factor seminorm: sum of the norms of all input errors
  of the second row, both signs: children of both systems, the mask, and the lifted offset
  `w̃^± = Λ.Lr ± (wS …)` (original offset value `0`, review m4).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Reference children tuple. -/
def refCh (Yr : Word d → ι → ℝ) (y : Word d) (x : ι) : Fin d → ℝ := fun i => Yr (y ++ [i]) x

/-- First factor `K^*_i = K_i(π a(z))`. -/
def KstS (d : ℕ) (Yr : Word d → ι → ℝ) (y : Word d) (i : Fin d) : ι → ℝ :=
  fun x => Kf d (center (AngularLoss.slope (refCh Yr y x))) i

/-- Second factor `Q_i = K^{ch}_i / K^*_i`. -/
def QS (P : CmpData d ι) (Yr : Word d → ι → ℝ) (y : Word d) (i : Fin d) : ι → ℝ :=
  fun x => P.Kch y i x / KstS d Yr y i x

/-- The offset symbol `(π a(z) - π b(y,y'))_i`. -/
def wS (P : CmpData d ι) (Yr : Word d → ι → ℝ) (y : Word d) (i : Fin d) : ι → ℝ :=
  fun x => center (AngularLoss.slope (refCh Yr y x)) i -
    center (secant (P.ch1 y x) (P.ch2 y x)) i

/-- `K^*_i ≥ κ_0 > 0` when the reference angles lie in `[0,2]`. -/
lemma KstS_ge (hd : 2 ≤ d) {Yr : Word d → ι → ℝ} (hYr : ∀ y x, Yr y x ∈ Set.Icc (0 : ℝ) 2)
    (y : Word d) (i : Fin d) (x : ι) : kappa0 d ≤ KstS d Yr y i x := by
  have hb : Box (refCh Yr y x) := fun j => hYr _ x
  have := (Kf_chord_bounds hd hb hb i).1
  have e : secant (refCh Yr y x) (refCh Yr y x) = AngularLoss.slope (refCh Yr y x) := by
    funext j; exact secant_self _ j
  rw [e] at this
  exact this

/-- **S8.19 (factorization)** `K^{ch} = K^* · Q`. -/
lemma KstS_mul_QS (hd : 2 ≤ d) (P : CmpData d ι) {Yr : Word d → ι → ℝ}
    (hYr : ∀ y x, Yr y x ∈ Set.Icc (0 : ℝ) 2) (y : Word d) (i : Fin d) :
    P.Kch y i = KstS d Yr y i * QS P Yr y i := by
  funext x
  have h := (kappa0_pos hd).trans_le (KstS_ge hd hYr y i x)
  simp only [Pi.mul_apply, QS]
  field_simp

/-- Index set of the second-row input errors. -/
abbrev SecIx (d : ℕ) := Bool × Option (Fin d × Fin 3)

/-- The second-row input-error operators. -/
def secErr (Λ : LiftSys ι w) (P : CmpData d ι) (Yr : Word d → ι → ℝ) (y : Word d) :
    SecIx d → Op ι
  | (σ, none) => Λ.err σ (P.J y)
  | (σ, some (i, 0)) => Λ.err σ (P.Y1 (y ++ [i]))
  | (σ, some (i, 1)) => Λ.err σ (P.Y2 (y ++ [i]))
  | (σ, some (i, 2)) => Λ.Lr σ (wS P Yr y i)

/-- The second-row seminorm (sum of norms of all input errors, both signs). -/
def secD (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι) (Yr : Word d → ι → ℝ)
    (y : Word d) : Seminorm ℂ (ι → ℂ) :=
  sumSN hw univ (secErr Λ P Yr y)

lemma card_SecIx : Fintype.card (SecIx d) = 2 * (3 * d + 1) := by
  simp [SecIx, Fintype.card_prod, Fintype.card_option]; ring

end CriticalCounting.Walks.Prop31.Sec8
