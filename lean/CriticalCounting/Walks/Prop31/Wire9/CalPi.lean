import CriticalCounting.Walks.Prop31.Wire9.CalSys

/-!
# Walks Prop 3.1, lane L17 (Wire9): the per-row data of (eq:rbound) on the continuation tree

Paper (§9.1 and §9.3): "Let `Π` be the diagonal indicator that the common live row lies outside the
small box. [...] On `1 − Π` use (eq:highmoment) [...] We supply `I_s` in (eq:rbound) [...]
`‖Π Z_s‖² ⪯ I_s + D_s(Z_s)²`."

Blueprint O9 (`Π = 1[J = 0 ∧ max_i |X_i| > 1/b]`), B4.1.5 (eq:highmoment, L10 `highmoment_J`),
B4.1.9, B4.3.3 (the `Π`-bound from markers, L14 `pi_bound_rb`), B4.0.2 (bounded `K̃_i`).

## Main statements
* `piN` (the indicator `Π` at a row), `piN_01`, **`highmoment_row`** (`Π = 0 ⇒ E_i K_i^{P₁} ≤ 1`).
* **`op_bound`**: `‖(K_i + A_i)u‖ ≤ C_K ‖u‖` with `C_K = 1 + 3√C_R + C(γ + 3γ)` from `RowHyp`
  (eq:pert) and `D ≤ γ‖·‖` (no extra hypothesis).
* **`pi_bound_row`**: if `Π = 1` forces the markers `1 ≤ c(M₀ + Σ_{z∈S_*} K(y,z) J_z)`, then
  `‖Π Z‖² ≤ max(1,2c)(D(Z)² + I)` with `I = c M₀ ‖Z‖² + 2c Σ_{z∈S_*} K(y,z) ‖J̃_z Z‖²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment

/-- **(eq:pert) ⇒ bounded row operators** (B4.0.2 for `K̃_i`). -/
lemma op_bound {d : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {C c γ KM BM : ℝ}
    {R : Row d ι} (hr : RowHyp w C c γ R) (hD : ∀ u, R.D u ≤ γ * nrm w u)
    (hK : ∀ i a, |R.K i a| ≤ KM) (hB : ∀ a, |R.B a| ≤ BM) (hKM : 0 ≤ KM) (hBM : 0 ≤ BM)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (i : Fin d) (u : ι → ℂ) :
    nrm w (R.op i u) ≤ (KM + C * (γ + γ * BM)) * nrm w u := by
  have h1 : nrm w (dg (R.K i) u) ≤ KM * nrm w u := by
    have := nrm_dg_le hw (k := R.K i) (m := KM) (hK i) u
    unfold Transport.nrm
    rw [show KM * √(nsq w u) = √(KM ^ 2 * nsq w u) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKM]]
    exact Real.sqrt_le_sqrt this
  have h2 : nrm w (dg R.B u) ≤ BM * nrm w u := by
    have := nrm_dg_le hw (k := R.B) (m := BM) hB u
    unfold Transport.nrm
    rw [show BM * √(nsq w u) = √(BM ^ 2 * nsq w u) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBM]]
    exact Real.sqrt_le_sqrt this
  have h3 := hr.pert1 i u
  have hAs := nrm_nonneg (w := w) (R.As i u)
  have hA : nrm w (R.A i u) ≤ C * (γ + γ * BM) * nrm w u := by
    have : nrm w (R.A i u) ≤ C * (R.D u + γ * nrm w (dg R.B u)) := by linarith
    refine this.trans ?_
    have hu := nrm_nonneg (w := w) u
    have := mul_le_mul_of_nonneg_left h2 hγ
    have := hD u
    nlinarith
  calc nrm w (R.op i u) ≤ nrm w (dg (R.K i) u) + nrm w (R.A i u) := nrm_add_le hw _ _
    _ ≤ _ := by nlinarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ) {s : ℕ}

open Classical in
/-- **`Π` at row `y`**: no vacancy at the site and some child offset outside the `1/b`-ball. -/
def piN (y : List (Fin d)) : AsgS Ω s → ℝ := fun a =>
  if nJ c.Dw s (tβ P c χ t y) a = 0 ∧ ∃ i, 1 / c.b ^ 2 <
      (cY0 P s (tWf P c χ t y) (tβ P c χ t y) i a - yStar d) ^ 2 +
        (cY1 P s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i a - yStar d) ^ 2 then 1 else 0

lemma piN_01 (y : List (Fin d)) (a : AsgS Ω s) :
    piN P c χ t (s := s) y a = 0 ∨ piN P c χ t (s := s) y a = 1 := by
  unfold piN; split_ifs <;> simp

/-- **(eq:highmoment) where `Π = 0`** (L10 `highmoment_J`). -/
theorem highmoment_row (hd : 2 ≤ d) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) {P1 : ℕ} (hP : 1 ≤ P1)
    (hbC : hmC0 d c.κ₀ * P1 ≤ c.b) (y : List (Fin d)) (a : AsgS Ω s)
    (h : piN P c χ t (s := s) y a = 0) :
    (∑ i, nK P c.Dw s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) c.κ₀ c.b i a ^ P1) / d ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  unfold nK
  refine highmoment_J hd hκ0 hκ hP hbC (fun k => angO_box hd _ _) (fun k => angO_box hd _ _)
    (nJ_01 c.Dw s _ a) fun hJ i => ?_
  unfold piN at h
  split_ifs at h with hc
  · exact absurd h one_ne_zero
  · push Not at hc
    exact hc hJ i

variable {w : AsgS Ω s → ℝ} (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys (AsgS Ω s) w)

/-- **The `Π`-bound at a row from its markers** (L14 `pi_bound_rb`, B4.3.3). -/
theorem pi_bound_row (Sst : Finset V) (R₀ : ℕ) (sg : Bool) (y : List (Fin d))
    {cc M0 : ℝ} (hc : 0 ≤ cc) (hM0 : 0 ≤ M0)
    (hmark : ∀ a, piN P c χ t (s := s) y a = 1 →
      1 ≤ cc * (M0 + ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * maskS c.Dw ∅ z s a))
    (Z : AsgS Ω s → ℂ) {PPi : ℝ} (hP1 : 1 ≤ PPi) (hP2 : 2 * cc ≤ PPi) :
    0 ≤ cc * M0 * nsq w Z + 2 * cc * ∑ z ∈ Sst, kW P c χ t Sst R₀ y z *
        nsq w (Λ.L sg (cx (maskS c.Dw ∅ z s)) Z) ∧
    nsq w (dg (piN P c χ t (s := s) y) Z) ≤
      PPi * (calDs P c χ t hw Λ Sst R₀ y Z ^ 2 + (cc * M0 * nsq w Z + 2 * cc *
        ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * nsq w (Λ.L sg (cx (maskS c.Dw ∅ z s)) Z))) := by
  have hJ01 : ∀ z (a : AsgS Ω s), maskS c.Dw ∅ z s a = 0 ∨ maskS c.Dw ∅ z s a = 1 := by
    intro z a; unfold maskS; split_ifs <;> simp
  refine Away.pi_bound_rb hw (piN P c χ t y) (piN_01 P c χ t y) Sst (kW P c χ t Sst R₀ y)
    (kW_nonneg P c χ t Sst R₀ y) (fun z => maskS c.Dw ∅ z s) hJ01 hc hM0 hmark Z
    (fun z => Λ.L sg (cx (maskS c.Dw ∅ z s)) Z) ?_ hP1 hP2
  -- the error part is dominated by the extra seminorm term
  have herr : ∀ z, Λ.L sg (cx (maskS c.Dw ∅ z s)) Z - dg (maskS c.Dw ∅ z s) Z =
      Λ.err sg (maskS c.Dw ∅ z s) Z := by
    intro z; simp [LiftSys.err, LiftSys.Lr]
  simp only [herr]
  have hx := calDx_sq P c χ t hw Λ Sst R₀ y Z
  have hle : ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * nsq w (Λ.err sg (maskS c.Dw ∅ z s) Z) ≤
      calDx P c χ t hw Λ Sst R₀ y Z ^ 2 := by
    rw [hx, Fintype.sum_prod_type]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ Sst) fun z _ _ =>
      mul_nonneg (kW_nonneg P c χ t Sst R₀ y z) (nsq_nonneg hw _)).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    exact single_le_sum (f := fun σ' : Bool => kW P c χ t Sst R₀ y z *
      nsq w (Λ.err σ' (maskS c.Dw ∅ z s) Z))
      (fun σ' _ => mul_nonneg (kW_nonneg P c χ t Sst R₀ y z) (nsq_nonneg hw _)) (mem_univ sg)
  refine hle.trans ?_
  have h0 := apply_nonneg (calD0 P c χ t hw Λ y) Z
  have h1 := apply_nonneg (calDx P c χ t hw Λ Sst R₀ y) Z
  simp only [calDs, Seminorm.coe_add, Pi.add_apply]
  nlinarith

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
