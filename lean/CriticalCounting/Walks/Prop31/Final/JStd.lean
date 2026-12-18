import CriticalCounting.Walks.Prop31.Final.JCore

/-!
# Walks Prop 3.1, lane L18-J: standing data of the joins and the core at a context

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2 and §7 "Where the
bounds apply"): every node of §9 has a prior of the form `D ∪ E_p ∪ D_{<t} ∪ C_{<s} ∪ (local)`; the
`p`-independent part `D ∪ D_{<t} ∪ C_{<s}` costs `≤ V_b + 2S` (word list `≤ S` by (W1), continuation
lists `≤ 2S` by the cutoff), the outer part `E_p` costs `≤ S` on retained prefixes.

## Contents
* `JStd`: the standing data of Prop 6.1 used by the four joins, for a context `c0` (L13 `Ctx`).
* `emit_cost`: `b(D_{<t}) ≤ S` for supported words (W1, W3).
* **`core_ctx`**: `JCoreProp` at a context: for any `p`-independent prior `D₀ ⊇ D` of cost
  `≤ V_b + 2S` and any optional site whose predecessor lies in `D₀`,
  `Σ_p µ(p) ‖W̃_p u‖² ≤ (64e⁵b²)² C L^K (G_{S_*}(x, y) + 2(n+2)e^{-L²}) ‖u‖²`
  (`G = 0` at a missing site, L13's `gO`).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

/-- **Standing data of the joins** (all among Prop 6.1's hypotheses for `sysOf P Sst ℓ σ q ρ`, the
context `c0` of §9 and the mask data of L8/L15). -/
structure JStd (S Vb β L : ℝ) (sbar : V → ℝ) (B : ℝ) : Prop where
  hd : 2 ≤ d
  inj : PortInj P
  hρw : c0.ρw = rhoS ρ
  hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw
  hSst : c0.Sst = Sst
  hScut : c0.Scut = 2 * S
  α0 : 0 < c0.α
  α1 : c0.α ≤ 1
  trial : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β
  S0 : 0 ≤ S
  dir : ∃ u₀, DirStart P Sst c0.st u₀ ∧ u₀ ∈ c0.D
  qD : ∀ j, q j ∈ c0.D
  Dcost : AccLe G d Sst (indS c0.D) Vb
  hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)
  W3 : W3live P Sst σ q ρ
  W1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
    (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S
  sb0 : ∀ z, 0 ≤ sbar z
  cov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
    (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sbar z
  small : ∀ z ∈ Sst, c0.α * √(sbar z) ≤ 1
  hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B
  mask : 2 * c0.α * √B ≤ β
  thr : Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ S
  loc : ∀ z, AccLe G d Sst (Geom.nbW G [z]) S
  β0 : 0 < β
  sl : (c0.s : ℝ) ≤ L
  hm : m ≤ 2 * (Fintype.card V + 2)
  κ0 : 0 ≤ c0.κ₀
  κ1 : c0.κ₀ ≤ 1
  b1 : 1 ≤ c0.b
  βb : β ≤ 1 / (8 * c0.b)

variable {P Sst σ q ρ c0}

/-- `b(D_{<t}) ≤ S` for a supported word (W1, W3). -/
lemma emit_cost {S Vb β L B : ℝ} {sbar : V → ℝ} (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    {j : Fin m} {χ : Word d (ℓ j)} (hχ : ρ.p j χ ≠ 0) {t : ℕ} (ht : t ≤ ℓ j + 1) :
    AccLe G d Sst (indS (emit P (σ j) χ t)) S := by
  refine (h.W1 j χ hχ).mono (fun z => ?_) le_rfl
  have hw := wDart_isSome_of_live P Sst σ q (h.W3 j χ hχ).2.2 (ℓ j)
  rw [nbW_nomPath_eq P (h.hq j) hw z]
  refine (WordA.indS_erUp_le P _ χ t z).trans ?_
  unfold nbhdList
  refine le_add_of_nonneg_of_le (nbO_nonneg (G := G) _ _) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ht)
    (fun _ _ _ => nbO_nonneg (G := G) _ _)

/-- A node with no site has zero calibrated difference. -/
lemma nodeW_none {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} (κ₀ b : ℝ) (v : V)
    (Wf : Asg Ω → Finset V) : nodeW G d κ₀ b v Wf none = 0 := by
  funext a
  simp [nodeW, calW, angO]

/-- **The core at a context.** -/
theorem core_ctx {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 0 ≤ L₈) (hC : 1 ≤ C)
    (hcore : JCoreProp d L₈ C Cβ K) {S Vb β L B : ℝ}
    {sbar : V → ℝ} (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹)
    {D₀ : Finset V} (hDsub : c0.D ⊆ D₀) (hD₀ : AccLe G d Sst (indS D₀) (Vb + 2 * S))
    (yo : Option V) (hpred : ∀ y, yo = some y → ∃ ι u, P.nbr y ι = some u ∧ u ∈ D₀)
    (u0 : Asg (Supp ρ) → ℂ) :
    ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
      nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
        (fun a => (pSet P c0.st p \ D₀) \ Asg.U c0.Dw a) yo) u0) ≤
      calK c0.b * C * L ^ K * (gO (G := G) (d := d) Sst c0.st.x yo +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s u0 := by
  rcases yo with _ | y
  · have hz : ∀ p : Pref d, nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b
        (pEnd P c0.st p) (fun a => (pSet P c0.st p \ D₀) \ Asg.U c0.Dw a) none) u0) = 0 := by
      intro p
      rw [nodeW_none, lift_zero, nrm2_zero_fn]
    rw [sum_eq_zero fun p _ => by rw [hz p, mul_zero]]
    have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [h.hρw]; exact rhoS_pos ρ
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
    have hL0 : 0 ≤ L := by linarith
    have hnu := nrm2_nonneg hρ c0.s u0
    have := calK_nonneg c0.b
    have : (0 : ℝ) ≤ gO (G := G) (d := d) Sst c0.st.x none := le_rfl
    have : 0 ≤ L ^ K := pow_nonneg hL0 K
    have : (0 : ℝ) ≤ C := by linarith
    positivity
  · obtain ⟨ι, u, hyu, huD⟩ := hpred y rfl
    obtain ⟨u₀, hdir, hu₀⟩ := h.dir
    rw [h.hρw, h.hDw]
    exact hcore V G P h.inj Sst m ℓ σ q ρ c0.α S Vb β c0.s h.α0 h.α1 h.trial h.S0 c0.st u₀ hdir
      D₀ (hDsub hu₀) (fun j => hDsub (h.qD j)) hD₀ y ι u hyu huD sbar h.sb0 h.cov h.small B
      h.hB h.mask L hL h.thr h.loc h.β0 hβL h.sl h.hm c0.sg c0.κ₀ c0.b h.κ0 h.κ1 h.b1 h.βb u0

end CriticalCounting.Walks.Prop31.Final
