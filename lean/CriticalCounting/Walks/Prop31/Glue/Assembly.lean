import CriticalCounting.Walks.Prop31.Glue.Cmp
import CriticalCounting.Walks.Prop31.Sec8.ChordT

/-!
# Glue/Assembly: L8's chord transport and individual bound for L6's concrete instance

Lane L12 (glue), integration check. Paper (proof of Lemma 8.1, tex 645):

> For a single index stop at `z_j`, fixed failure, or the auxiliary cutoff. … Terminal operators are
> bounded by (eq:trial). Hence (eq:back) bounds each individual summand by `C‖u‖²` without the
> partition assumption.

L8 proves `Sec8.chord_THyp` / `Sec8.individual_bound` for abstract Setting-C data. Here they are
instantiated with the glue of this lane: the `LiftSys` of L6's lifts (`liftSysL6`), the comparison
data of two priors (`cmpOf`), `CmpHyp` (`cmpHyp_of`), `TrialSub` for both angle families
(`trialSub_sysOf`, from L6's `Trial`) and for the mask (`trialSub_mask`, from L6's
`mask_prefix_sum`). The only §8 hypothesis left abstract is `hAO` (`PertHyp` at the chord rows; see
`ChordAO.pertHyp_chordR` for its reduction to the analytic data of the chord coefficient).

## Main statements
* `chord_THyp_L6`: the chord rows of `cmpOf` satisfy L4's `THyp` (all hypotheses of Lemma 7.1).
* `individual_bound_L6`: `‖Z_v‖² ≤ C'_ch (2+2β)² ‖u‖² · P(nonzero stop)` for `Z = (-1)^{|p|}(Ỹ² − Ỹ¹)u`
  on `ℋ_s` (L6's lifts, both priors at the same start).

## Hypotheses (all explicit)
L6's `Trial(s, V_b, β)`; admissible priors `D₁`, `D₂` at `st₀`; a prefix-closed cutoff `keep` with the
cost condition for kept prefixes (`hcost₁`, `hcost₂`); a stopping rule stopping every cut, dead or
prior-blocked row (`hstop`); L6's mask hypotheses (`hinj`, `hcov`, `hsmall`) and a Green bound `B`
with `4α²B ≤ γ_J²`; `hAO`; L8's smallness.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC Lift Asg
open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **Lemma 7.1's hypotheses for the chord rows of L6's instance** (L8's `chord_THyp`). -/
theorem chord_THyp_L6 (hd : 2 ≤ d) (hinj : PortInj P) {α S Vb β : ℝ} (hα : 0 < α) (s : ℕ)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β) {st₀ : HState V d} {D₁ D₂ : Finset V}
    (hD₁ : (sysOf P Sst ℓ σw qw ρ).Adm st₀ D₁) (hD₂ : (sysOf P Sst ℓ σw qw ρ).Adm st₀ D₂)
    (keep stop : List (Fin d) → Bool) (hkeep : ∀ q r, keep (q ++ r) = true → keep q = true)
    (hcost₁ : ∀ q sq, keep q = true → runL P st₀ q = some sq →
      (sysOf P Sst ℓ σw qw ρ).Cst (D₁ ∪ (Sst \ sq.S)) (Vb + 100 * S))
    (hcost₂ : ∀ q sq, keep q = true → runL P st₀ q = some sq →
      (sysOf P Sst ℓ σw qw ρ).Cst (D₂ ∪ (Sst \ sq.S)) (Vb + 100 * S))
    (hstop : ∀ p, stop p = false → keep p = true ∧ (∀ i, keep (p ++ [i]) = true) ∧
      ∃ sp, runL P st₀ p = some sp ∧ sp.x ∉ D₁ ∧ sp.x ∉ D₂)
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2) (σ : Bool) {Cp γ : ℝ}
    (hAO : ∀ p, stop p = false → PertHyp (piW (rhoS ρ) s) Cp γ
      (chordR (fun a => (piW_pos (rhoS_pos ρ) s a).le) (liftSysL6 (rhoS_pos ρ) s hα) σ
        (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (u : AsgS (Supp ρ) s → ℂ) (v : Transport.Word d) (n : ℕ) :
    THyp (piW (rhoS ρ) s) (max (CCh d) Cp) (cCh d) γ stop
      (chordR (fun a => (piW_pos (rhoS_pos ρ) s a).le) (liftSysL6 (rhoS_pos ρ) s hα) σ
        (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s))
      (Zc (liftSysL6 (rhoS_pos ρ) s hα) σ (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s) u)
      v n := by
  obtain ⟨u₀, hdir₀, -⟩ := hD₁.1
  exact chord_THyp hd _ _ σ (cmpHyp_of P hd _ hdir₀.1 D₁ D₂ keep stop s hstop)
    (trialSub_sysOf P Sst hα s hT hD₁ keep hkeep hcost₁)
    (trialSub_sysOf P Sst hα s hT hD₂ keep hkeep hcost₂)
    (trialSub_mask P hinj Sst hα s hdir₀ ∅ keep sbar hs0 hcov hsmall hB hγJ) hAO hγ0 hγ u v n

/-- **The individual bound (S8.12) for L6's instance** (L8's `individual_bound`). -/
theorem individual_bound_L6 (hd : 2 ≤ d) (hinj : PortInj P) {α S Vb β : ℝ} (hα : 0 < α)
    (s : ℕ) (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β) (hβ : 0 ≤ β) {st₀ : HState V d}
    {D₁ D₂ : Finset V}
    (hD₁ : (sysOf P Sst ℓ σw qw ρ).Adm st₀ D₁) (hD₂ : (sysOf P Sst ℓ σw qw ρ).Adm st₀ D₂)
    (keep stop : List (Fin d) → Bool) (hkeep : ∀ q r, keep (q ++ r) = true → keep q = true)
    (hcost₁ : ∀ q sq, keep q = true → runL P st₀ q = some sq →
      (sysOf P Sst ℓ σw qw ρ).Cst (D₁ ∪ (Sst \ sq.S)) (Vb + 100 * S))
    (hcost₂ : ∀ q sq, keep q = true → runL P st₀ q = some sq →
      (sysOf P Sst ℓ σw qw ρ).Cst (D₂ ∪ (Sst \ sq.S)) (Vb + 100 * S))
    (hstop : ∀ p, stop p = false → keep p = true ∧ (∀ i, keep (p ++ [i]) = true) ∧
      ∃ sp, runL P st₀ p = some sp ∧ sp.x ∉ D₁ ∧ sp.x ∉ D₂)
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2) (σ : Bool) {Cp γ : ℝ}
    (hAO : ∀ p, stop p = false → PertHyp (piW (rhoS ρ) s) Cp γ
      (chordR (fun a => (piW_pos (rhoS_pos ρ) s a).le) (liftSysL6 (rhoS_pos ρ) s hα) σ
        (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsm : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (u : AsgS (Supp ρ) s → ℂ) (v : Transport.Word d) :
    nsq (piW (rhoS ρ) s)
        (Zc (liftSysL6 (rhoS_pos ρ) s hα) σ
          (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s) u v) ≤
      CprCh d Cp * (2 + 2 * β) ^ 2 * nsq (piW (rhoS ρ) s) u *
        tE stop (nzStop (cmpOf P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D₁ D₂ keep stop s)) v n := by
  obtain ⟨u₀, hdir₀, -⟩ := hD₁.1
  exact individual_bound hd _ _ σ (cmpHyp_of P hd _ hdir₀.1 D₁ D₂ keep stop s hstop) hβ
    (trialSub_sysOf P Sst hα s hT hD₁ keep hkeep hcost₁)
    (trialSub_sysOf P Sst hα s hT hD₂ keep hkeep hcost₂)
    (trialSub_mask P hinj Sst hα s hdir₀ ∅ keep sbar hs0 hcov hsmall hB hγJ) hAO hγ0 hγ n hsm u v

end CriticalCounting.Walks.Prop31.Glue
