import CriticalCounting.Walks.Prop31.Wire9.CalRB

/-!
# Walks Prop 3.1, lane L17 (Wire9): `ExtHyps.RB` from L10's `rbound` (B4.2.13)

See `CalRB.lean` for the paper passage and the tree row functional `Itr`.

## Main statements
* **`hrow_cal`**: L10 `rbound`'s per-row hypothesis at every nonstopped row of the continuation
  tree: `Π ∈ {0,1}`, (eq:highmoment) on `Π = 0`, `‖K̃_i‖ ≤ C_K = 1 + 3√C_R + 4Cγ`, `Itr ≥ 0`,
  `‖ΠZ‖² ≤ max(1,2c)(D(Z)² + Itr)` (B4.3.3), given the markers `hmark` (B4.3.2).
* **`rb_tree`**: `Q̂_t ≤ C_b·rbConst·(E_γ‖Z_σ‖^r + M_t^{r−2} E_γ Σ_{s<σ} I_s)`, `r = 1 + 2/P₁`, for
  `M_t > 0` — L13's `ExtHyps.RB`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Moment

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) (hρw : c.ρw = rhoS ρ) (hα : 0 < c.α)
  (Sst : Finset V) (R₀ : ℕ)

/-- The operator constant `C_K`. -/
def CKc (d : ℕ) (C γ : ℝ) : ℝ := (1 + 3 * √(CR d)) + C * (γ + γ * 3)

lemma Itr_nonneg {cc : ℝ} (hc : 0 ≤ cc) {M0 : List (Fin d) → ℝ} (hM0 : ∀ y, 0 ≤ M0 y)
    (y : List (Fin d)) : 0 ≤ Itr P c χ t hα Sst R₀ cc M0 y := by
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) c.s a := fun a => (piW_pos (rhoS_pos ρ) c.s a).le
  unfold Itr
  have h1 : 0 ≤ (if y = [] then nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα y) else 0) := by
    split_ifs
    · exact nsq_nonneg hw _
    · exact le_rfl
  have h2 := nsq_nonneg hw (Zt P c χ t hα y)
  have h3 := sum_nonneg fun z (_ : z ∈ Sst) => mul_nonneg (kW_nonneg P c χ t Sst R₀ y z)
    (nsq_nonneg hw ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg) (cx (maskS c.Dw ∅ z c.s))
      (Zt P c χ t hα y)))
  have h4 := hM0 y
  positivity

/-- **L10 `rbound`'s per-row hypothesis** on the continuation tree. -/
theorem hrow_cal (hd : 2 ≤ d) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b)
    {C γ : ℝ} {n : ℕ}
    (hT : THyp (piW (rhoS ρ) c.s) C (cR d) γ (tstop P c χ t) (Rt' P c χ t hα Sst R₀)
      (Zt P c χ t hα) [] n) (hγ0 : 0 ≤ γ) (hC : 0 ≤ C)
    {P1 : ℕ} (hP : 1 ≤ P1) (hbC : hmC0 d c.κ₀ * P1 ≤ c.b)
    {cc : ℝ} (hc : 0 ≤ cc) {M0 : List (Fin d) → ℝ} (hM0 : ∀ y, 0 ≤ M0 y)
    (hmark : ∀ y, tstop P c χ t y = false → y ≠ [] → ∀ a, piN P c χ t (s := c.s) y a = 1 →
      1 ≤ cc * (M0 y + ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * maskS c.Dw ∅ z c.s a)) :
    ∀ x : List (Fin d), x.length < n → tstop P c χ t ([] ++ x) = false →
      (∀ a, piN P c χ t (s := c.s) ([] ++ x) a = 0 ∨ piN P c χ t (s := c.s) ([] ++ x) a = 1) ∧
      (∀ a, piN P c χ t (s := c.s) ([] ++ x) a = 0 →
        (∑ i, (Rt' P c χ t hα Sst R₀ ([] ++ x)).K i a ^ P1) / d ≤ 1) ∧
      (∀ i u, Transport.nrm (piW (rhoS ρ) c.s) ((Rt' P c χ t hα Sst R₀ ([] ++ x)).op i u) ≤
        CKc d C γ * Transport.nrm (piW (rhoS ρ) c.s) u) ∧
      0 ≤ Itr P c χ t hα Sst R₀ cc M0 ([] ++ x) ∧
      nsq (piW (rhoS ρ) c.s) (dg (piN P c χ t (s := c.s) ([] ++ x)) (Zt P c χ t hα ([] ++ x))) ≤
        max 1 (2 * cc) * ((Rt' P c χ t hα Sst R₀ ([] ++ x)).D (Zt P c χ t hα ([] ++ x)) ^ 2 +
          Itr P c χ t hα Sst R₀ cc M0 ([] ++ x)) := by
  intro x hx hs
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) c.s a := fun a => (piW_pos (rhoS_pos ρ) c.s a).le
  simp only [List.nil_append] at hs ⊢
  have hrow := hT.row x hx (by simpa using hs)
  have hDle : ∀ u, (Rt' P c χ t hα Sst R₀ x).D u ≤ γ * Transport.nrm (piW (rhoS ρ) c.s) u :=
    fun u => by simpa using hT.D_le hγ0 hx (by simpa using hs) u
  refine ⟨fun a => piN_01 P c χ t x a,
    fun a h => highmoment_row P c χ t hd hκ0 hκ hP hbC x a h, fun i u => ?_,
    Itr_nonneg P c χ t hα Sst R₀ hc hM0 x, ?_⟩
  · have hK0 : (0 : ℝ) ≤ 1 + 3 * √(CR d) := by positivity
    exact op_bound hw hrow hDle (K_le P c χ t hα Sst R₀ hd hκ0 hκ hb x) (B_le P c χ t hα Sst R₀ hd x)
      hK0 (by norm_num) hγ0 hC i u
  · have hI0 := Itr_nonneg P c χ t hα Sst R₀ hc hM0 x
    have hP1 : (1 : ℝ) ≤ max 1 (2 * cc) := le_max_left _ _
    have hD2 := sq_nonneg ((Rt' P c χ t hα Sst R₀ x).D (Zt P c χ t hα x))
    by_cases hx0 : x = []
    · -- the root: `‖ΠZ‖² ≤ ‖Z‖² ≤ I`
      have h1 : nsq (piW (rhoS ρ) c.s) (dg (piN P c χ t (s := c.s) x) (Zt P c χ t hα x)) ≤
          nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα x) := by
        have := nrm_dg_le hw (k := piN P c χ t (s := c.s) x) (m := 1) (fun a => by
          rcases piN_01 P c χ t x a with h | h <;> rw [h] <;> norm_num) (Zt P c χ t hα x)
        simpa using this
      have h2 : nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα x) ≤ Itr P c χ t hα Sst R₀ cc M0 x := by
        unfold Itr
        rw [if_pos hx0]
        have h3 := sum_nonneg fun z (_ : z ∈ Sst) => mul_nonneg (kW_nonneg P c χ t Sst R₀ x z)
          (nsq_nonneg hw ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg) (cx (maskS c.Dw ∅ z c.s))
            (Zt P c χ t hα x)))
        have h4 := nsq_nonneg hw (Zt P c χ t hα x)
        have h5 := hM0 x
        have : 0 ≤ cc * (M0 x * nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα x) + 2 * ∑ z ∈ Sst,
            kW P c χ t Sst R₀ x z * nsq (piW (rhoS ρ) c.s) ((liftSysL6 (rhoS_pos ρ) c.s hα).L
              (sgnB c.sg) (cx (maskS c.Dw ∅ z c.s)) (Zt P c χ t hα x))) := by positivity
        linarith
      nlinarith
    · obtain ⟨-, hpi⟩ := pi_bound_row P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) Sst R₀
        (sgnB c.sg) x hc (hM0 x) (hmark x (by simpa using hs) hx0) (Zt P c χ t hα x)
        hP1 (le_max_right _ _)
      refine hpi.trans (le_of_eq ?_)
      unfold Itr
      rw [if_neg hx0]
      simp only [Rt', calRow]
      ring

include hρw in
/-- **`ExtHyps.RB` (B4.2.13)** from L10's `rbound` on the calibrated continuation tree. -/
theorem rb_tree (hd : 2 ≤ d) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b)
    {C γ : ℝ} {H : ℕ}
    (hT : THyp (piW (rhoS ρ) c.s) C (cR d) γ (tstop P c χ t) (Rt' P c χ t hα Sst R₀)
      (Zt P c χ t hα) [] H) (hγ0 : 0 ≤ γ) (hC : 1 ≤ C)
    {K : ℕ} (hK : H ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ cR d ^ 3)
    {P1 : ℕ} (hP : 4 ≤ P1) (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d)
    (hbC : hmC0 d c.κ₀ * P1 ≤ c.b)
    {cc : ℝ} (hc : 0 ≤ cc) {M0 : List (Fin d) → ℝ} (hM0 : ∀ y, 0 ≤ M0 y)
    (hmark : ∀ y, tstop P c χ t y = false → y ≠ [] → ∀ a, piN P c χ t (s := c.s) y a = 1 →
      1 ≤ cc * (M0 y + ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * maskS c.Dw ∅ z c.s a))
    (hβ : rbD d C (cR d) P1 (CKc d C γ) (max 1 (2 * cc)) * betaW d C (cR d) γ K ≤
      gainC d C (cR d) P1 / 4)
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbp : ∀ (γ' : Word d H) k, k < c.cSig P χ t γ' →
      c.cB P χ t γ' k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c.s) (Rt' P c χ t hα Sst R₀) (Zt P c χ t hα)
        (pl [] γ' k))
    (I : Word d H → ℕ → ℝ)
    (hIdom : ∀ (γ' : Word d H) k, k < c.cSig P χ t γ' →
      Itr P c χ t hα Sst R₀ cc M0 (pl [] γ' k) ≤ I γ' k)
    (hμ : 0 < c.μC P χ t) :
    c.Qhat P H (rP P1) χ t ≤ Cb * rbConst d C (cR d) P1 (CKc d C γ) (max 1 (2 * cc)) *
      ((wordFilt d H (by omega)).E (fun γ' => c.cZ P χ t γ' (c.cSig P χ t γ') ^ rP P1) +
        c.μC P χ t ^ (rP P1 - 2) * c.EIc P (by omega) H I χ t) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hcR : 0 < cR d := lt_min (by have := Sec8.cP_pos hd; positivity) (by norm_num)
  have hcR1 : cR d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hCK : 1 ≤ CKc d C γ := by
    unfold CKc
    have := Real.sqrt_nonneg (CR d)
    have : 0 ≤ C * (γ + γ * 3) := by positivity
    linarith
  have hrb := rbound hT hC hcR hcR1 hγ0 hK hsmall hP hγ (piN P c χ t (s := c.s))
    (Itr P c χ t hα Sst R₀ cc M0) hCK (by positivity)
    (hrow_cal P c χ t hα Sst R₀ hd hκ0 hκ hb hT hγ0 (by linarith) (by omega) hbC hc hM0 hmark)
    hβ hμ
  have hQ := Qhat_le_tS P c χ t hρw hα (r := rP P1) hd0 (Rt' P c χ t hα Sst R₀) hCb hbp
  have hE := E_eq_tE P c χ t hρw hα (r := rP P1) (H := H) hd0
  have hI := tS_le_EIc P c χ t hd0 (Itr P c χ t hα Sst R₀ cc M0) I hIdom
  have hrc : 0 ≤ rbConst d C (cR d) P1 (CKc d C γ) (max 1 (2 * cc)) := by
    unfold rbConst gainC
    have : 0 ≤ max 1 (2 * cc) := le_trans zero_le_one (le_max_left _ _)
    have : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
    positivity
  have hμr : 0 ≤ c.μC P χ t ^ (rP P1 - 2) := Real.rpow_nonneg hμ.le _
  calc c.Qhat P H (rP P1) χ t ≤ Cb * _ := hQ
    _ ≤ Cb * (rbConst d C (cR d) P1 (CKc d C γ) (max 1 (2 * cc)) *
          (tE (tstop P c χ t) (fun y => Transport.nrm (piW (rhoS ρ) c.s) (Zt P c χ t hα y) ^ rP P1)
            [] H + c.μC P χ t ^ (rP P1 - 2) *
              tS (tstop P c χ t) (Itr P c χ t hα Sst R₀ cc M0) [] H)) :=
        mul_le_mul_of_nonneg_left hrb hCb
    _ ≤ _ := by
        rw [← hE, mul_assoc]
        gcongr

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
