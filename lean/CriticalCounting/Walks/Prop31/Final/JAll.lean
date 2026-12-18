import CriticalCounting.Walks.Prop31.Final.JRet

/-!
# Walks Prop 3.1, lane L18-J: the four joins of §9 with common constants

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2 (eq:M) and §9.3):
(eq:join) at the word nodes (`hJoin`), at the in-range continuation nodes (`hJ`, `hJz`), and the
weighted join of the return terms (`hJW`), each with the bounded calibration multiplier removed.

## Main statements
* `JCoreProp_mono`, `JWProp_mono`, **`exists_consts`**: one set of constants `L₈, C, C_β, K`
  (depending on `d` only) for both cores.
* **`joins_all`**: for those constants, every instance with the standing data `JStd`,
  `L ≥ L₈ + log(n+2)` and `β ≤ L^{-C_β}` satisfies
  - `hJoin` with `P_J = (64e⁵b²)² C L^K ‖u‖²`, `δ_J = 2(n+2)e^{-L²}`;
  - `hJ`, `hJz` (every `z`), `hJW` (every `W`) with the **common** `M = (64e⁵b²)² C L^K max(1, ‖u‖²)`,
    `ε₀ = 2(n+2)e^{-L²}`, `nu = ‖u‖²`, `nuJ z = ‖(mask_z)~u‖²`,
    `E_b = (64e⁵b²)² C (4W+15)(n+2)² e^{-L²} ‖u‖²`.

## Deviation (interface)
L14's `hJW` carries `M` without the factor `nu` while `hJ` carries `M·nu`; since every integrand is
quadratic in `u`, a common `M` must contain `max(1, nu)` (with `‖u‖ = 1`, `M = (64e⁵b²)² C L^K`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk

lemma inv_pow_anti {L : ℝ} (hL : 1 ≤ L) {a b : ℕ} (hab : a ≤ b) : (L ^ b)⁻¹ ≤ (L ^ a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hL hab)

/-- Monotonicity of the core in its constants. -/
lemma JCoreProp_mono {d : ℕ} {L₈ C L₈' C' : ℝ} {Cβ K Cβ' K' : ℕ} (h : JCoreProp d L₈ C Cβ K)
    (hL₈' : 1 ≤ L₈') (hL : L₈ ≤ L₈') (hC : C ≤ C') (hC0 : 0 ≤ C) (hβ : Cβ ≤ Cβ') (hK : K ≤ K') :
    JCoreProp d L₈' C' Cβ' K' := by
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L hL' hthr hloc hβ0 hβL hsl hm sg κ₀ b hκ hκ1 hb
    hβb u0
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hL1 : 1 ≤ L := by linarith
  have h1 := h V G P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L (by linarith) hthr hloc hβ0
    (hβL.trans (inv_pow_anti hL1 hβ)) hsl hm sg κ₀ b hκ hκ1 hb hβb u0
  refine h1.trans ?_
  have hX : 0 ≤ (gr G d Sst st.x y + 2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) *
      nrm2 (rhoS ρ) sl u0 := mul_nonneg (by have := gr_nonneg G d Sst st.x y; positivity)
        (nrm2_nonneg (rhoS_pos ρ) sl u0)
  have hKK : L ^ K ≤ L ^ K' := pow_le_pow_right₀ hL1 hK
  have hCL : C * L ^ K ≤ C' * L ^ K' := mul_le_mul hC hKK (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left hCL (calK_nonneg b)
  have := mul_le_mul_of_nonneg_right this hX
  calc calK b * C * L ^ K * (gr G d Sst st.x y + 2 * ((Fintype.card V : ℝ) + 2) *
        Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0
      = calK b * (C * L ^ K) * ((gr G d Sst st.x y + 2 * ((Fintype.card V : ℝ) + 2) *
        Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0) := by ring
    _ ≤ calK b * (C' * L ^ K') * ((gr G d Sst st.x y + 2 * ((Fintype.card V : ℝ) + 2) *
        Real.exp (-(L ^ 2))) * nrm2 (rhoS ρ) sl u0) := this
    _ = _ := by ring

/-- Monotonicity of the weighted core in its constants. -/
lemma JWProp_mono {d : ℕ} {L₈ C L₈' C' : ℝ} {Cβ K Cβ' K' : ℕ} (h : JWProp d L₈ C Cβ K)
    (hL₈' : 1 ≤ L₈') (hL : L₈ ≤ L₈') (hC : C ≤ C') (hC0 : 0 ≤ C) (hβ : Cβ ≤ Cβ') (hK : K ≤ K') :
    JWProp d L₈' C' Cβ' K' := by
  intro V _ _ G _ P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L hL' hthr hloc hβ0 hβL hsl hm sg κ₀ b hκ hκ1 hb
    hβb u0 Act r Φ φ hr0 hrΦ hφ0 hφ3 hdom
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hL1 : 1 ≤ L := by linarith
  have h1 := h V G P hinj Sst m ℓ σw qw ρ α S Vb β sl hα hα1 hT hS st u₀ hdir D₀ hu₀D hqD hD₀
    y ι u hyu huD sbar hs0 hcov hsmall B hB hαB L (by linarith) hthr hloc hβ0
    (hβL.trans (inv_pow_anti hL1 hβ)) hsl hm sg κ₀ b hκ hκ1 hb hβb u0 Act r Φ φ hr0 hrΦ hφ0 hφ3
    hdom
  refine h1.trans ?_
  have hnu := nrm2_nonneg (rhoS_pos ρ) sl u0
  have hΦ : 0 ≤ Φ := (hr0 ⟨0, Fin.elim0⟩).trans (hrΦ _)
  have hS0 : 0 ≤ ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω :=
    sum_nonneg fun ω _ => mul_nonneg (HardCore.Geometry.wt_nonneg d ω) (hφ0 ω)
  have hK0 := calK_nonneg b
  have hKK : L ^ K ≤ L ^ K' := pow_le_pow_right₀ hL1 hK
  have hCL : C * L ^ K ≤ C' * L ^ K' := mul_le_mul hC hKK (by positivity) (by linarith)
  have hA : calK b * C * L ^ K * nrm2 (rhoS ρ) sl u0 *
      ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω ≤
      calK b * C' * L ^ K' * nrm2 (rhoS ρ) sl u0 *
      ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCL hK0)
      (mul_nonneg hnu hS0)
    calc _ = calK b * (C * L ^ K) * (nrm2 (rhoS ρ) sl u0 *
          ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω) := by ring
      _ ≤ calK b * (C' * L ^ K') * (nrm2 (rhoS ρ) sl u0 *
          ∑ ω ∈ Join.pathsIn G univ st.x y, HardCore.Geometry.wt d ω * φ ω) := this
      _ = _ := by ring
  have hB' : calK b * C * (9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 * Real.exp (-(L ^ 2)) *
      nrm2 (rhoS ρ) sl u0 ≤ calK b * C' * (9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 *
      Real.exp (-(L ^ 2)) * nrm2 (rhoS ρ) sl u0 := by
    have hY : 0 ≤ (9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 * Real.exp (-(L ^ 2)) *
        nrm2 (rhoS ρ) sl u0 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hK0) hY
    calc _ = calK b * C * ((9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 *
          Real.exp (-(L ^ 2)) * nrm2 (rhoS ρ) sl u0) := by ring
      _ ≤ calK b * C' * ((9 + 2 * Φ) * ((Fintype.card V : ℝ) + 2) ^ 2 *
          Real.exp (-(L ^ 2)) * nrm2 (rhoS ρ) sl u0) := this
      _ = _ := by ring
  exact add_le_add hA hB'

/-- **Common constants for both cores.** -/
theorem exists_consts {d : ℕ} (hd : 2 ≤ d) : ∃ (L₈ C : ℝ) (Cβ K : ℕ), 1 ≤ L₈ ∧ 1 ≤ C ∧
    JCoreProp d L₈ C Cβ K ∧ JWProp d L₈ C Cβ K := by
  obtain ⟨L₁, C₁, Cβ₁, K₁, hL₁, hC₁, h₁⟩ := exists_core hd
  obtain ⟨L₂, C₂, Cβ₂, K₂, hL₂, hC₂, h₂⟩ := exists_wcore hd
  refine ⟨max L₁ L₂, max C₁ C₂, max Cβ₁ Cβ₂, max K₁ K₂, le_trans hL₂ (le_max_right _ _),
    le_trans hC₁ (le_max_left _ _), ?_, ?_⟩
  · exact JCoreProp_mono h₁ (le_trans hL₂ (le_max_right _ _)) (le_max_left _ _) (le_max_left _ _)
      (by linarith) (le_max_left _ _) (le_max_left _ _)
  · exact JWProp_mono h₂ (le_trans hL₂ (le_max_right _ _)) (le_max_right _ _) (le_max_right _ _)
      (by linarith) (le_max_right _ _) (le_max_right _ _)

/-- **The four joins of §9 with common constants** (B4 I7(a), I7(b)): `hJoin` (L17's
`oneWord_wired`, lead's `oneWord_wiredC`), `hJ` and `hJz` (cut-off `zNc`, `zJc`, lead's
`third_wiredC`), `hJW` (unchanged `retN`), for every instance with the standing data `JStd`. -/
theorem joins_all {d : ℕ} (hd : 2 ≤ d) : ∃ (L₈ C : ℝ) (Cβ K : ℕ), 1 ≤ L₈ ∧ 1 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
      (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
      (c0 : Ctx V d (Supp ρ)) {S Vb β L B : ℝ} {sbar : V → ℝ},
      JStd P Sst σ q ρ c0 S Vb β L sbar B →
      L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L → β ≤ (L ^ Cβ)⁻¹ →
    -- (J1) `hJoin`, `P_J = (64e⁵b²)² C L^K ‖u‖²`, `δ_J = 2(n+2)e^{-L²}`
    (∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) ≤
        calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
          (gO (G := G) (d := d) Sst c0.st.x (wPiv P (σ j) χ t) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2)))) ∧
      ∀ i : Fin d, ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a) (wDart P (σ j) χ t) i)
          (slotNbO P (wDart P (σ j) χ t) i)) c0.u) ≤
        calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
          (gO (G := G) (d := d) Sst c0.st.x (slotNbO P (wDart P (σ j) χ t) i) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2)))) ∧
    -- (J2) `hJ`, `M = (64e⁵b²)² C L^K max(1, ‖u‖²)`, `ε₀ = 2(n+2)e^{-L²}`, `nu = ‖u‖²`
    (∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zNc P Sst σ ρ c0 p j χ t s γ ≤
        calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) *
          (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u) ∧
    -- (J3) `hJz`, every `z`, `nuJ z = ‖(mask_z)~u‖²`
    (∀ z, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJc P Sst σ ρ c0 p j χ t s γ z ≤
        calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) *
          (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) *
          nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) ∧
    -- (J4) `hJW`, every window `W`, `E_b = (64e⁵b²)² C (4W+15)(n+2)² e^{-L²} ‖u‖²`
    (∀ W : ℕ, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * retN P Sst σ ρ c0 W p j χ t s γ ≤
        calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) *
          ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
            ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W
              (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω +
        calK c0.b * C * (4 * (W : ℝ) + 15) * ((Fintype.card V : ℝ) + 2) ^ 2 *
          Real.exp (-(L ^ 2)) * nrm2 c0.ρw c0.s c0.u) := by
  obtain ⟨L₈, C, Cβ, K, hL₈, hC, hcore, hw⟩ := exists_consts hd
  refine ⟨L₈, C, Cβ, K, hL₈, hC, ?_⟩
  intro V _ _ G _ P Sst m ℓ σ q ρ c0 S Vb β L B sbar h hL hβL
  have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [h.hρw]; exact rhoS_pos ρ
  have hnu := nrm2_nonneg hρ c0.s c0.u
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hL1 : 1 ≤ L := by linarith
  have hA : 0 ≤ calK c0.b * C * L ^ K := by
    have := calK_nonneg c0.b
    have : 0 ≤ L ^ K := by positivity
    have : (0 : ℝ) ≤ C := by linarith
    positivity
  have hmax : (1 : ℝ) ≤ max 1 (nrm2 c0.ρw c0.s c0.u) := le_max_left _ _
  have hmax' : nrm2 c0.ρw c0.s c0.u ≤ max 1 (nrm2 c0.ρw c0.s c0.u) := le_max_right _ _
  have hE : 0 ≤ 2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2)) := by positivity
  refine ⟨hJoin_of_core (by linarith) hC hcore h hL hβL, ?_, ?_, ?_⟩
  · intro j χ t ht s γ
    refine (hJ_of_core (by linarith) hC hcore h hL hβL j χ t ht s γ).trans ?_
    have hX : 0 ≤ (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u :=
      mul_nonneg (add_nonneg (green_nonneg _ _) hE) hnu
    have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hmax) hX
    linarith [show calK c0.b * C * L ^ K * (green (Geom.onSet G Sst) d c0.st.x
        (endV P (cstF P Sst σ c0.D j χ t) s γ) + 2 * ((Fintype.card V : ℝ) + 2) *
        Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u = calK c0.b * C * L ^ K *
        ((green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u) by ring,
      show calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) *
        (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u =
        calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) *
        ((green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u) by ring]
  · intro z j χ t ht s γ
    refine (hJz_of_core (by linarith) hC hcore h hL hβL z j χ t ht s γ).trans ?_
    have hnz := nrm2_nonneg hρ c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)
    have hX : 0 ≤ (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) *
        nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u) :=
      mul_nonneg (add_nonneg (green_nonneg _ _) hE) hnz
    have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hmax) hX
    calc _ = calK c0.b * C * L ^ K * ((green (Geom.onSet G Sst) d c0.st.x
          (endV P (cstF P Sst σ c0.D j χ t) s γ) + 2 * ((Fintype.card V : ℝ) + 2) *
          Real.exp (-(L ^ 2))) *
          nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) := by ring
      _ ≤ calK c0.b * C * L ^ K * max 1 (nrm2 c0.ρw c0.s c0.u) * ((green (Geom.onSet G Sst) d
          c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + 2 * ((Fintype.card V : ℝ) + 2) *
          Real.exp (-(L ^ 2))) *
          nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) := this
      _ = _ := by ring
  · intro W j χ t ht s γ
    refine (hJW_of_wcore hL₈ hC hw h hL hβL W j χ t ht s γ).trans (add_le_add ?_ le_rfl)
    have hF0 : 0 ≤ ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
        ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W
          (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω :=
      sum_nonneg fun ω hω => mul_nonneg (by positivity) (Fret_nonneg_Wd P h.hd W ht γ ω hω)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax' hA) hF0

end CriticalCounting.Walks.Prop31.Final
