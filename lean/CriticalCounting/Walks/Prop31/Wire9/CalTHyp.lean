import CriticalCounting.Walks.Prop31.Wire9.CalCar0

/-!
# Walks Prop 3.1, lane L17 (Wire9): the continuation tree satisfies the hypotheses of Lemma 7.1

Paper (§9.1–§9.3; B4.1.6): "Consider a finite tree of ordinary nodes (frozen at a stopping time
`σ`) [...] Then at each nonterminal node the row data satisfy (eq:row) [...] and (eq:pert) [...]
If (eq:car) holds for `D` with `γ ≤ 1/P` (B4.3.1), Lemma 7.1 applies."

Blueprint B4.1.6, B4.2.13 ("The continuation tree satisfies the hypotheses of B4.1.12 (nodes
before `σ` ordinary; B4.1.6; (eq:car) by B4.3.1)").

## Main statements
* `car_Ds`: (eq:car) for the full seminorm `D = D⁰ + Dx` from every subtree root.
* **`cal_THyp`**: L4's `THyp w C c γ stop R Z [] n` for the calibrated continuation tree on L6's
  `ℋ_s` (`liftSysL6`), with `C = max(C̄_R + C_R, C_p)`, `c = c_R`, given: (eq:pert) at every
  nonstopped row (`hAO`, B4.1.6 — lane L16), the subtree (eq:trial) families agreeing with the
  rows (`Agree`, supplied in `CalTrial.lean`), the mask coverage data, and the smallness
  `2(2(2d+3))²(dβ² + γ_J²) + 16α²(R₀+1)K_dℓ B ≤ γ²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j))) {α : ℝ} (hα : 0 < α) (s : ℕ)

namespace Ctx'

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- The seminorm family of the calibrated rows on L6's `ℋ_s`. -/
abbrev DsL (Sst : Finset V) (R₀ : ℕ) : List (Fin d) → Seminorm ℂ (AsgS (Supp ρ) s → ℂ) :=
  calDs P c χ t (fun a => (piW_pos (rhoS_pos ρ) s a).le) (liftSysL6 (rhoS_pos ρ) s hα) Sst R₀

/-- The row constant of the calibrated rows. -/
def CcalR (κ₀ b Cp : ℝ) : ℝ := max (CRbar d κ₀ b + CR d) Cp

/-- The (eq:car) constant. -/
def carConst (β γJ R₀ B : ℝ) : ℝ :=
  2 * ((2 * (2 * (d : ℝ) + 3)) ^ 2 * (d * β ^ 2 + γJ ^ 2)) +
    2 * (2 * (4 * α ^ 2 * ((R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V))) * B))

/-- **(eq:car) for the full seminorm.** -/
theorem car_Ds (hd : 2 ≤ d) (hinj : PortInj P) (hτ1 : c.τ₀ ≤ 1) {Sst : Finset V}
    (hstS : c.st.S ⊆ Sst) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D)
    (R₀ : ℕ) {Y1f Y2f Jf : List (Fin d) → AsgS (Supp ρ) s → ℝ} {β γJ : ℝ}
    (h1 : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Y1f β)
    (h2 : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Y2f β)
    (hJ : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Jf γJ) (hag : Agree P c χ t Y1f Y2f Jf)
    (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c.Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z ∈ Sst, green (Geom.onSet G Sst) d x z * sb z ≤ B)
    (q : List (Fin d)) (n : ℕ) (u : AsgS (Supp ρ) s → ℂ) :
    tS (tstop P c χ t) (fun y => DsL P ρ hα s c χ t Sst R₀ y u ^ 2) q n ≤
      carConst (V := V) (d := d) (α := α) β γJ R₀ B * nsq (piW (rhoS ρ) s) u := by
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) s a := fun a => (piW_pos (rhoS_pos ρ) s a).le
  have h0 := car_D0 P c χ t hw (liftSysL6 (rhoS_pos ρ) s hα) hd h1 h2 hJ hag q n u
  have hx := car_Dx P ρ hα s c χ t hd hinj hτ1 hstS hq₀ hq₀D R₀ sb hsb hcov hsmall hB0 hB q n u
  calc _ ≤ tS (tstop P c χ t) (fun y => 2 * calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) s hα) y u ^ 2 +
        2 * calDx P c χ t hw (liftSysL6 (rhoS_pos ρ) s hα) Sst R₀ y u ^ 2) q n :=
        tS_mono _ fun x _ _ => calDs_sq_le P c χ t hw _ Sst R₀ _ u
    _ = 2 * tS (tstop P c χ t) (fun y => calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) s hα) y u ^ 2) q n +
        2 * tS (tstop P c χ t)
          (fun y => calDx P c χ t hw (liftSysL6 (rhoS_pos ρ) s hα) Sst R₀ y u ^ 2) q n := by
        rw [tS_add, tS_mul_left, tS_mul_left]
    _ ≤ _ := by
        unfold carConst
        nlinarith

/-- **Lemma 7.1's hypotheses for the calibrated continuation tree** (B4.1.6 + B4.3.1). -/
theorem cal_THyp (hd : 2 ≤ d) (hinj : PortInj P) (hτ1 : c.τ₀ ≤ 1) (hκ0 : 0 < c.κ₀)
    (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b) {Sst : Finset V} (hstS : c.st.S ⊆ Sst) {q₀ : V}
    (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D) (R₀ : ℕ) (sg : Bool)
    {Cp γ : ℝ} (hγ0 : 0 ≤ γ)
    (hAO : ∀ y, tstop P c χ t y = false → PertHyp (piW (rhoS ρ) s) Cp γ
      (calRow P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg (DsL P ρ hα s c χ t Sst R₀) y))
    {Y1f Y2f Jf : List (Fin d) → AsgS (Supp ρ) s → ℝ} {β γJ : ℝ}
    (h1 : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Y1f β)
    (h2 : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Y2f β)
    (hJ : TrialSub (liftSysL6 (rhoS_pos ρ) s hα) Jf γJ) (hag : Agree P c χ t Y1f Y2f Jf)
    (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c.Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z ∈ Sst, green (Geom.onSet G Sst) d x z * sb z ≤ B)
    (hγ : carConst (V := V) (d := d) (α := α) β γJ R₀ B ≤ γ ^ 2)
    (u : AsgS (Supp ρ) s → ℂ) (n : ℕ) :
    THyp (piW (rhoS ρ) s) (CcalR (d := d) c.κ₀ c.b Cp) (cR d) γ (tstop P c χ t)
      (calRow P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg (DsL P ρ hα s c χ t Sst R₀))
      (calZ P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg u) [] n where
  w_nonneg a := (piW_pos (rhoS_pos ρ) s a).le
  row x _ hs := cal_rowHyp P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg hd hκ0 hκ hb _ _
    (hAO _ hs) (fun a => (piW_pos (rhoS_pos ρ) s a).le) hγ0
  car x _ u' := by
    refine (car_Ds P ρ hα s c χ t hd hinj hτ1 hstS hq₀ hq₀D R₀ h1 h2 hJ hag sb hsb hcov hsmall
      hB0 hB _ _ u').trans ?_
    exact mul_le_mul_of_nonneg_right hγ (nsq_nonneg (fun a => (piW_pos (rhoS_pos ρ) s a).le) u')
  recur x _ hs := cal_recur P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg hd hτ1 hq₀ hq₀D _ u _ hs

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
