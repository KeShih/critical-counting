import CriticalCounting.Walks.Prop31.Wire9.CalTree

/-!
# Walks Prop 3.1, lane L17 (Wire9): recursion and rows of the continuation tree (B4.1.2, B4.1.6)

Paper (§9.1, tex 707–716): "Then `−W = E_i K_i W_i` [...] Conditions (eq:row) hold with
`B² = E_i|X_i|² + J` [...] (eq:pert) follows from the analytic observation."

Blueprint B4.1.2 (calibrated recursion, lifted), B4.1.4 (eq:realcal, L10 `realcal_rowform`),
B4.1.6 (eq:pert from the analytic observation: carried as L8's `PertHyp` at each row, lane L16).

## Main statements
* `drt_pred_any`: every nominal dart has its predecessor among the start's predecessor and the
  erasures so far; `tβ_pred`: the predecessor of a tree node's site is never alive.
* **`cal_recur`**: `Z_y = E_i (K_i + A_i) Z_{y·i}` at every nonstopped node.
* **`cal_rowHyp`**: L4's `RowHyp w C c γ` at every node, `C = max(C̄_R + C_R, C_p)`, `c = c_R`
  (L10), given `PertHyp w C_p γ` (B4.1.6) at that node.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Glue

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

/-- Every nominal dart has its predecessor among `u₀` (the start's) and the erasures so far. -/
lemma drt_pred_any {b₀ : Dart V d} {u₀ : V} (h₀ : P.nbr b₀.1 b₀.2 = some u₀) {H : ℕ}
    (γ : Word d H) : ∀ j (b : Dart V d), drt P (some b₀) γ j = some b →
      ∃ u, P.nbr b.1 b.2 = some u ∧ (u = u₀ ∨ u ∈ erUp P (some b₀) γ j) := by
  intro j
  induction j with
  | zero => intro b hb; cases hb; exact ⟨u₀, h₀, Or.inl rfl⟩
  | succ j ih =>
    intro b hb
    by_cases hj : j < H
    · obtain ⟨b', -, hn, hmem⟩ := drt_pred_step P _ γ hj hb
      exact ⟨b'.1, hn, Or.inr hmem⟩
    · rw [drt_succ_of_le P _ γ (not_lt.1 hj)] at hb
      obtain ⟨u, hu, h⟩ := ih b hb
      exact ⟨u, hu, h.imp_right fun hm => erUp_mono P _ γ (Nat.le_succ j) hm⟩

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- The predecessor of a tree node's site is never in the node's residual. -/
lemma tβ_pred {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D)
    (y : List (Fin d)) {bt : Dart V d} (hbt : tβ P c χ t y = some bt) :
    ∃ u, P.nbr bt.1 bt.2 = some u ∧ u ∉ tR P c χ t y := by
  rcases hw : wDart P c.σ₀ χ t with _ | b₀
  · simp [tβ, Ctx.cDart, hw, drt_none] at hbt
  · obtain ⟨u₁, hu₁, h₁⟩ := drt_pred_any P (b₀ := c.σ₀) hq₀ χ t b₀ hw
    have hbt' : drt P (some b₀) (wordOf y) y.length = some bt := by
      simpa [tβ, Ctx.cDart, hw] using hbt
    obtain ⟨u, hu, h⟩ := drt_pred_any P hu₁ (wordOf y) y.length bt hbt'
    refine ⟨u, hu, fun hR => ?_⟩
    simp only [tR, Ctx.cR, cRes, Ctx.Rt, wRes, hw, mem_sdiff, mem_union, notMem_empty,
      or_false] at hR
    obtain ⟨⟨⟨-, huD⟩, huE⟩, huC⟩ := hR
    rcases h with rfl | h
    · rcases h₁ with rfl | h₁
      · exact huD hq₀D
      · exact huE h₁
    · exact huC h

variable {s : ℕ} {w : AsgS Ω s → ℝ} (Λ : LiftSys (AsgS Ω s) w) (sg : Bool)

lemma vavg_smul (a : ℂ) (f : Fin d → AsgS Ω s → ℂ) :
    vavg (fun i => a • f i) = a • vavg f := by
  unfold vavg; rw [← smul_sum, smul_comm]

/-- **B4.1.2 on the tree**: `Z_y = E_i (K_i + A_i) Z_{y·i}` at every nonstopped node. -/
theorem cal_recur (hd : 2 ≤ d) (hτ1 : c.τ₀ ≤ 1) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀)
    (hq₀D : q₀ ∈ c.D) (Ds : List (Fin d) → Seminorm ℂ (AsgS Ω s → ℂ)) (u : AsgS Ω s → ℂ)
    (y : List (Fin d)) (hns : tstop P c χ t y = false) :
    calZ P c χ t Λ sg u y =
      vavg fun i => (calRow P c χ t Λ sg Ds y).op i (calZ P c χ t Λ sg u (y ++ [i])) := by
  classical
  have hns' : ¬ c.cStop P χ t (wordOf y) y.length := by
    simp only [tstop, decide_eq_false_iff_not, not_exists, not_and] at hns
    exact hns _ le_rfl
  obtain ⟨bt, hbt, hbR, hbv, -⟩ := nonstop_site P c χ t (wordOf y) y.length hτ1 hns'
  have hbt' : tβ P c χ t y = some bt := hbt
  have hmem : ∀ a, bt.1 ∈ tWf P c χ t y a ↔ bt.1 ∉ Asg.U c.Dw a := by
    intro a; rw [tWf_eq]; simp only [mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨hbR, h⟩⟩
  obtain ⟨u₁, hu₁, hu₁R⟩ := tβ_pred P c χ t hq₀ hq₀D y hbt'
  have hpred : ∀ u', P.nbr bt.1 bt.2 = some u' → ∀ a, u' ∉ tWf P c χ t y a := by
    intro u' hu' a hmem'
    have : u' = u₁ := Option.some_injective _ (hu'.symm.trans hu₁)
    subst this
    rw [tWf_eq] at hmem'
    exact hu₁R (mem_sdiff.1 hmem').1
  have hrec := node_cal_lift P c.Dw s hd Λ sg (c.vT P) (tWf P c χ t y) bt c.κ₀ c.b hmem hpred hbv u
  have hch : ∀ i, (calRow P c χ t Λ sg Ds y).op i (calZ P c χ t Λ sg u (y ++ [i])) =
      ((-1 : ℂ) ^ (y.length + 1)) • Λ.Lr sg (nK P c.Dw s (c.vT P) (tWf P c χ t y) (some bt) c.κ₀ c.b i)
        (Λ.L sg (cW P s (c.vT P) (tWf P c χ t y) (some bt) c.κ₀ c.b i) u) := by
    intro i
    rw [calRow_op, calZ, nW_snoc, hbt', List.length_append, List.length_singleton, map_smul]
  simp only [hch]
  rw [vavg_smul, calZ, hbt', hrec, pow_succ, smul_neg, mul_neg_one, neg_smul]

/-- Angles at nodes lie in `[0, 2]`. -/
lemma angO_box (hd : 2 ≤ d) (W : Finset V) (y : Option V) : angO G d W y ∈ Set.Icc (0 : ℝ) 2 := by
  rcases y with _ | y
  · exact ⟨le_rfl, by simp [angO]⟩
  · have h := hcAngle_mem (G := G) hd W y
    exact ⟨h.1, h.2.trans (HardCore.A0_lt_two hd).le⟩

/-- **L4's `RowHyp` at a node** from (eq:realcal) and (eq:pert). -/
theorem cal_rowHyp (hd : 2 ≤ d) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b)
    (Ds : List (Fin d) → Seminorm ℂ (AsgS Ω s → ℂ)) (y : List (Fin d)) {Cp γ : ℝ}
    (hp : PertHyp w Cp γ (calRow P c χ t Λ sg Ds y)) (hw : ∀ x, 0 ≤ w x) (hγ : 0 ≤ γ) :
    RowHyp w (max (CRbar d c.κ₀ c.b + CR d) Cp) (cR d) γ (calRow P c χ t Λ sg Ds y) := by
  have hbox0 : ∀ a, AngularLoss.Chord.Box (fun k => cY0 P s (tWf P c χ t y) (tβ P c χ t y) k a) :=
    fun a k => angO_box hd _ _
  have hbox1 : ∀ a, AngularLoss.Chord.Box (fun k => cY1 P s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) k a) :=
    fun a k => angO_box hd _ _
  have hJ := fun a => nJ_01 c.Dw s (tβ P c χ t y) a
  haveI : NeZero d := ⟨by omega⟩
  have hp' := hp.mono hw (le_max_right (CRbar d c.κ₀ c.b + CR d) Cp) hγ
  exact {
    K_nonneg := fun i a => (realcal hd hκ0 hκ hb (hbox0 a) (hbox1 a) (hJ a)).1 i
    B_nonneg := fun a => Real.sqrt_nonneg _
    row1 := fun a => (realcal_rowform hd hκ0 hκ hb (hbox0 a) (hbox1 a) (hJ a)).1
    row2 := fun i a => ((realcal_rowform hd hκ0 hκ hb (hbox0 a) (hbox1 a) (hJ a)).2 i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    adj := fun i u z => Λ.err_adj sg _ u z
    pert1 := hp'.pert1
    pert2 := hp'.pert2 }

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
