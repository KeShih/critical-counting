import CriticalCounting.Walks.Prop31.Concrete8.JoinNode

/-!
# Concrete8/JoinW: the weighted join (B3 S8.30) on the concrete objects

Lane L15. Paper (§8, "Joining two paths", tex 690–692):

> One may multiply the split sum by any common nonnegative function of the joined word.

B3 **S8.30**: for `φ : SP(x,y) → [0, Φ]`,
`Σ_{p good} d^{-|p|} A_p Σ_π d^{-|π|} φ(p·π) ≤ P₈ Σ_{ω good} d^{-|ω|} φ(ω)‖u‖² + Φ·|V|·C_I·ε_W‖u‖²`.

**`join_weighted_concrete`**: L9's `Join.join_weighted` with `Lemma81Hyp := lemma81_concrete` and the bad
joined-word mass `badW_le`, for the concrete `Uf = UfC` (query start `st`, prior `D₀ ∪ (V ∖ S(s₀))`),
`A_p = Uf/(h_p + δ)` on good prefixes (`GoodIC`), good joined words `GoodWC (b0 L) K₀ ε₀`. The
consumer (lane L14, `hJW`) applies it with `φ = Fret(g_γ, ·)`.

## Deviations
None (the bad-word mass `ε_W = (d+1)/d · 2|V| e^{-c₀L⁴}` is explicit).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

variable (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **S8.30 on the concrete objects.** -/
theorem join_weighted_concrete (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α)
    (sl : ℕ) (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {s₀ : HState V d} {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {D₀ : Finset V}
    (hu₀ : u₀ ∈ D₀ ∪ (univ \ s₀.S)) (hq : ∀ j, qw j ∈ D₀ ∪ (univ \ s₀.S))
    (hDc : AccLe G d Sst (indS (D₀ ∪ (univ \ s₀.S))) (Vb + 93 * Sp))
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {ε0 a δ γ γ1 γ2 σ1 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hsm : Small81 d hd (Fintype.card V) (Fintype.card V) β γJ a ε0
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) δ γ γ1 γ2 σ1)
    (hεδ : ((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) ≤ δ)
    (σ : Sgn) (u : Lift.Asg (Supp ρ) → ℂ)
    (φ : List V → ℝ) {Φ : ℝ} (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ Φ) :
    ∑ p ∈ (Join.tree P s₀).filter
        (fun p => GoodIC G d Sst Sp (Join.vlist P s₀ p.1 p.2).reverse),
        ((d : ℝ) ^ p.1)⁻¹ * (UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u
            (univ \ Join.resSet P s₀ D₀ p) (Join.vx P s₀ p) /
          (Join.resG G d (Join.resSet P s₀ D₀ p) (Join.vx P s₀ p) st.x + δ)) *
        ∑ π ∈ Join.pathsIn G (Join.resSet P s₀ D₀ p) (Join.vx P s₀ p) st.x,
          HardCore.Geometry.wt d π * φ (Join.joinW P s₀ p π)
      ≤ P8C d hd β a δ σ1 (Geom.b0 L)
            (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) *
          nrm2 (rhoS ρ) sl u *
          ∑ ω ∈ (Join.pathsIn G univ s₀.x st.x).filter (fun ω => GoodWC G d Sst Sp (Geom.b0 L)
              (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) ε0 ω.reverse),
            HardCore.Geometry.wt d ω * φ ω
        + Φ * Fintype.card V * (CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2 * nrm2 (rhoS ρ) sl u) *
          (((d : ℝ) + 1) / d * (Fintype.card V * (2 * Real.exp (-(c₀ * L ^ 4))))) := by
  have hH := lemma81_concrete P hd hinj hα sl hT hSp hdir hu₀ hq hDc sbar hs0 hcov hsmall hB hγJ
    hthr hloc hL hc₀ (b := Geom.b0 L)
    (K₀ := 1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) hsm σ u
  have hCp : 0 ≤ CprCh d (Holo.Cch d hd) := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) (Holo.Cch d hd))
    positivity
  have hnu0 := nrm2_nonneg (rhoS_pos ρ) sl u
  have hbadW := badW_le hd (degree_le_of_portNumbering P) (Sst := Sst) s₀.x st.x (Sp := Sp)
    hε0 hε1 (by have := Geom.cmax_nonneg d; linarith) hL hc₀
  exact Join.join_weighted hinj hH hsm.δ0 hεδ (by positivity) hbadW φ hφ0 hφ

end CriticalCounting.Walks.Prop31.Concrete8
