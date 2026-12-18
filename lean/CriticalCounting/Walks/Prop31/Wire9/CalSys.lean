import CriticalCounting.Walks.Prop31.Wire9.CalTrial

/-!
# Walks Prop 3.1, lane L17 (Wire9): Lemma 7.1's hypotheses for the continuation tree of one
departure, on the concrete system `Lift.sysOf`

Blueprint B4.2.13 ("The continuation tree satisfies the hypotheses of B4.1.12 (nodes before `σ`
ordinary; B4.1.6; (eq:car) by B4.3.1 [...])"), B4.3.1, B4.0.1, I1 (eq:trial), I2 (eq:J), I11.

## Main statement
**`cal_THyp_sys`**: for a context `c` of the concrete system (`c.ρw = π`, `c.Dw = D_j`,
`c.Sst = S_*`), an ordinary departure `t` whose root is not stopped, L6's `Trial α S s V_b β`,
the costs of the outer prefix (`c_P`), the prior (`c_D`), `{v}` (`c_v`) with
`c_P + c_D + S_cut + c_v ≤ V_b + 100 S`, the mask coverage `s̄` with `α√s̄ ≤ 1`,
`Σ_z G(x,z)s̄(z) ≤ B` on `S_*`, `4α²B ≤ γ_J²`, and the smallness `carConst ≤ γ²`:
L4's `THyp` holds for the calibrated continuation tree, given only (eq:pert) at its rows (`hAO`,
B4.1.6, lane L16).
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
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σw : Fin m → Dart V d) (qw : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  {α : ℝ} (hα : 0 < α) (s : ℕ)

namespace Ctx'

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- **Lemma 7.1's hypotheses on the continuation tree of one ordinary departure.** -/
theorem cal_THyp_sys (hd : 2 ≤ d) (hinj : PortInj P) (hSst : c.Sst = Sst)
    (hDw : c.Dw = (sysOf P Sst ℓ σw qw ρ).Dw) (hqD : ∀ j, qw j ∈ c.D)
    (hτ1 : c.τ₀ ≤ 1) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d) (hb : 0 < c.b)
    (hstS : c.st.S ⊆ Sst) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D)
    (hroot : tstop P c χ t [] = false)
    {S Vb β : ℝ} (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β)
    {cP cD cv : ℝ} (hP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP)
    (hD : AccLe G d Sst (indS c.D) cD) (hpre : AccLe G d Sst (c.preL P χ t) c.Scut)
    (hv : AccLe G d Sst (indS {c.vT P}) cv) (hcv : 0 ≤ cv)
    (hrange : cP + cD + c.Scut + cv ≤ Vb + 100 * S)
    (R₀ : ℕ) (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sb z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2) (sg : Bool) {Cp γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : carConst (V := V) (d := d) (α := α) β γJ R₀ B ≤ γ ^ 2)
    (hAO : ∀ y, tstop P c χ t y = false → PertHyp (piW (rhoS ρ) s) Cp γ
      (calRow P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg (DsL P ρ hα s c χ t Sst R₀) y))
    (u : AsgS (Supp ρ) s → ℂ) (n : ℕ) :
    THyp (piW (rhoS ρ) s) (CcalR (d := d) c.κ₀ c.b Cp) (cR d) γ (tstop P c χ t)
      (calRow P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg (DsL P ρ hα s c χ t Sst R₀))
      (calZ P c χ t (liftSysL6 (rhoS_pos ρ) s hα) sg u) [] n := by
  subst hSst
  -- the root
  obtain ⟨bt₀, hbt₀, hbR, -, -⟩ := nonstop_site P c χ t (wordOf []) 0 hτ1
    (not_cStop_of_tstop P c χ t hroot le_rfl)
  have h0 : tβ P c χ t [] = some bt₀ := hbt₀
  obtain ⟨u₀, hu₀, hu₀R⟩ := tβ_pred P c χ t hq₀ hq₀D [] h0
  set R₀' := tR P c χ t []
  have hRS : R₀' ⊆ c.Sst := fun z hz => by
    simp only [R₀', tR, Ctx.cR, cRes, Ctx.Rt, wRes, mem_sdiff] at hz
    exact hstS (pSet_subset P c.st c.p hz.1.1.1)
  have hR : R₀' ⊆ c.Sst.erase u₀ := fun z hz =>
    mem_erase.2 ⟨fun e => hu₀R (e ▸ hz), hRS hz⟩
  set st₀ : HState V d := ⟨c.Sst.erase u₀, bt₀.1, bt₀.2⟩
  have hdir : DirStart P c.Sst st₀ u₀ := by
    refine ⟨⟨hR hbR, fun u' hu' => ?_⟩, hu₀, rfl⟩
    have : u' = u₀ := Option.some_injective _ (hu'.symm.trans hu₀)
    subst this; exact notMem_erase _ _
  have hqR : ∀ j, qw j ∉ R₀' := fun j hj => by
    simp only [R₀', tR, Ctx.cR, cRes, Ctx.Rt, wRes, mem_sdiff, mem_union, notMem_empty,
      or_false] at hj
    exact hj.1.1.2 (hqD j)
  have hAdm : ∀ X : Finset V, X = ∅ ∨ X = {c.vT P} →
      (sysOf P c.Sst ℓ σw qw ρ).Adm st₀ (univ \ (R₀' \ X)) := by
    intro X _
    exact ⟨⟨u₀, hdir, mem_sdiff.2 ⟨mem_univ _, fun h => hu₀R (mem_sdiff.1 h).1⟩⟩,
      fun j => mem_sdiff.2 ⟨mem_univ _, fun h => hqR j (mem_sdiff.1 h).1⟩⟩
  have hcost : ∀ X : Finset V, X = ∅ ∨ X = {c.vT P} → ∀ q sq, keepC P c χ t q = true →
      runL P st₀ q = some sq →
      (sysOf P c.Sst ℓ σw qw ρ).Cst ((univ \ (R₀' \ X)) ∪ (c.Sst \ sq.S)) (Vb + 100 * S) :=
    fun X hX q sq hk hq => cost_kept P c χ t h0 hR hP hD hpre hv hcv hrange X hX q sq hk hq
  have h1 := trialSub_sysOf P c.Sst hα s hT (hAdm ∅ (Or.inl rfl)) (keepC P c χ t)
    (keepC_prefix P c χ t) (hcost ∅ (Or.inl rfl))
  have h2 := trialSub_sysOf P c.Sst hα s hT (hAdm {c.vT P} (Or.inr rfl)) (keepC P c χ t)
    (keepC_prefix P c χ t) (hcost {c.vT P} (Or.inr rfl))
  have hJ := trialSub_mask P hinj c.Sst (σw := σw) (qw := qw) (ρ := ρ) hα s hdir ∅
    (keepC P c χ t) sb hsb hcov hsmall hB hγJ
  have hag := agree_of P c χ t (sysOf P c.Sst ℓ σw qw ρ).Dw s hτ1 hDw h0 hR (keepC P c χ t)
    (keepC_nonstop P c χ t)
  rw [sdiff_empty] at h1
  have hB' : ∀ x ∈ c.Sst, ∑ z ∈ c.Sst, green (Geom.onSet G c.Sst) d x z * sb z ≤ B :=
    fun x hx => (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun z _ _ => mul_nonneg (green_nonneg _ _) (hsb z)).trans (hB x hx)
  have hcov' : ∀ z ∈ c.Sst, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c.Dw j ω then 1 else 0) ≤ sb z := by
    rw [hDw]; exact hcov
  exact cal_THyp P ρ hα s c χ t hd hinj hτ1 hκ0 hκ hb hstS hq₀ hq₀D R₀ sg hγ0 hAO h1 h2 hJ hag
    sb hsb hcov' hsmall hB0 hB' hγ u n

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
