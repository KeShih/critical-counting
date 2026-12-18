import CriticalCounting.Walks.Prop31.Wire9.CalAO

/-!
# Walks Prop 3.1, lane L17 (Wire9): `hAO` from L16's `pertHyp_cal` (B4.1.6)

See `CalAO.lean`. **`hAO_cont`**: at every nonstopped row of the continuation tree, L8's
`PertHyp (piW π s) (Ccal d b) γ` holds for the calibrated row `Rt'`, given L6's `Trial α S s V_b β`
with `β ≤ γ`, the mask coverage `≤ P_m` with `e^{α√P_m} − 1 ≤ γ`, `γ ≤ rcal d b / 4`, `1 ≤ b`,
`0 < κ₀ ≤ kap d` and the range `c_P + c_D + S_cut + 2 c_loc ≤ V_b + 100 S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j)))

namespace Ctx'

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- **(eq:pert) at the continuation rows** (B4.1.6, L16 `pertHyp_cal`). -/
theorem hAO_cont (hd : 2 ≤ d) (Sst : Finset V) (σw : Fin m → Dart V d) (qw : Fin m → V)
    (hα : 0 < c.α) (B : Base P c Sst qw) (hSst : c.Sst = Sst)
    (hDw : c.Dw = (sysOf P Sst ℓ σw qw ρ).Dw) (hτ1 : c.τ₀ ≤ 1) (hκ0 : 0 < c.κ₀) (hκ : c.κ₀ ≤ kap d)
    (hb1 : 1 ≤ c.b) {S Vb β : ℝ} (hT : (sysOf P Sst ℓ σw qw ρ).Trial c.α S c.s Vb β) (hβ0 : 0 ≤ β)
    {cP cD : ℝ} (hP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP)
    (hD : AccLe G d Sst (indS c.D) cD)
    (hrange : cP + cD + c.Scut + 2 * cloc (Fintype.card V) d ≤ Vb + 100 * S)
    {Pm : ℝ} (hcov : ∀ z, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c.Dw j ω then 1 else 0) ≤ Pm)
    {γ : ℝ} (hγβ : β ≤ γ) (hγm : Real.exp (c.α * √Pm) - 1 ≤ γ) (hγr : γ ≤ rcal d c.b / 4)
    (ho : c.oC P χ t) (R₀ : ℕ) (y : List (Fin d)) (hns : tstop P c χ t y = false) :
    PertHyp (piW (rhoS ρ) c.s) (Ccal d hd c.b) γ (Rt' P c χ t hα Sst R₀ y) := by
  classical
  have hw : ∀ a, 0 < piW (rhoS ρ) c.s a := piW_pos (rhoS_pos ρ) c.s
  have hγ0 : 0 ≤ γ := hβ0.trans hγβ
  have hcl : 0 ≤ cloc (Fintype.card V) d := cloc_nonneg _ _
  obtain ⟨bt, hbt, -, -, -⟩ := nonstop_site P c χ t (wordOf y) y.length hτ1
    (not_cStop_of_tstop P c χ t hns le_rfl)
  have hbt' : tβ P c χ t y = some bt := hbt
  have hN := nodeIn_tree P ρ c χ t Sst qw B hSst hτ1 hP hD ho y hns
  rw [hbt'] at hN
  set Λ := liftSysL6 (rhoS_pos ρ) c.s hα
  -- input closeness
  have hc0 : ∀ i, OpLe (piW (rhoS ρ) c.s) (Λ.err (sgnB c.sg)
      (cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) i)) γ := by
    intro i
    have hNc := hN.child i (accLe_er P hd Sst bt i)
    have h := hNc.opLe hd hT hα hβ0 c.sg (by linarith)
    have e : (fun a : AsgS (Supp ρ) c.s => angO G d ((tR P c χ t y \ er P bt i) \
        Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) ((Sample.nom P bt i).map Prod.fst)) =
        cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) i := by
      funext a
      simp only [cY0, hbt', tWf_eq, ← hDw]
      congr 1
      · ext z; simp only [chRes, erD, erO, mem_sdiff]; tauto
      · exact map_fst_nstep P (some bt) i
    rw [e] at h
    exact opLe_mono h hγβ
  have hc1 : ∀ i, OpLe (piW (rhoS ρ) c.s) (Λ.err (sgnB c.sg)
      (cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i)) γ := by
    intro i
    have hNc := (hN.child i (accLe_er P hd Sst bt i)).erase (c.vT P)
      (accLe_singleton P hd Sst (c.vT P))
    have h := hNc.opLe hd hT hα hβ0 c.sg (by linarith)
    have e : (fun a : AsgS (Supp ρ) c.s => angO G d (((tR P c χ t y \ er P bt i).erase (c.vT P)) \
        Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) ((Sample.nom P bt i).map Prod.fst)) =
        cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i := by
      funext a
      simp only [cY1, hbt', tWf_eq, ← hDw]
      congr 1
      · ext z; simp only [chRes, erD, erO, mem_sdiff, mem_erase]; tauto
      · exact map_fst_nstep P (some bt) i
    rw [e] at h
    exact opLe_mono h hγβ
  have hcJ : OpLe (piW (rhoS ρ) c.s) (Λ.err (sgnB c.sg) (nJ c.Dw c.s (tβ P c χ t y))) γ := by
    have e : nJ c.Dw c.s (tβ P c χ t y) = maskS c.Dw ∅ bt.1 c.s := by
      funext a; simp [nJ, hbt', maskS]
    rw [e]
    exact opLe_mono (opLe_mask ρ hα c.s c.Dw bt.1 (hcov bt.1) (sgnB c.sg)) hγm
  -- the row's seminorm dominates every input error
  have hdom : ∀ k : CIx d, ∀ u, Transport.nrm (piW (rhoS ρ) c.s) (calErr P c χ t Λ y k u) ≤
      (Rt' P c χ t hα Sst R₀ y).D u := by
    intro k u
    have h1 := nrm_le_sumSN (fun a => (hw a).le) (t := univ) (calErr P c χ t Λ y) (mem_univ k) u
    have h2 := apply_nonneg (calDx P c χ t (fun a => (hw a).le) Λ Sst R₀ y) u
    change _ ≤ calD0 P c χ t (fun a => (hw a).le) Λ y u + calDx P c χ t (fun a => (hw a).le) Λ Sst R₀ y u
    exact h1.trans (le_add_of_nonneg_right h2)
  refine pertHyp_cal hd hw (isSimLift_sgn (rhoS_pos ρ) c.s hα c.sg) hκ0 hκ hb1 hγ0 hγr
    (fun k => cY0 P c.s (tWf P c χ t y) (tβ P c χ t y) k)
    (fun k => cY1 P c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) k)
    (nJ c.Dw c.s (tβ P c χ t y)) (fun k a => angO_box hd _ _) (fun k a => angO_box hd _ _)
    (nJ_01 c.Dw c.s _) ?_ _ (fun i a => rfl) (fun i => rfl) (fun i => rfl) (fun a => rfl) ?_
  · intro l
    rcases Sec8.Holo.idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · rw [calIn_iy]; exact hc0 k
    · rw [calIn_iy']; exact hc1 k
    · rw [calIn_iJ]; exact hcJ
  · intro l u
    rcases Sec8.Holo.idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · rw [calIn_iy]
      exact ⟨hdom (sgnB c.sg, some (some k, false)) u, hdom (!sgnB c.sg, some (some k, false)) u⟩
    · rw [calIn_iy']
      exact ⟨hdom (sgnB c.sg, some (some k, true)) u, hdom (!sgnB c.sg, some (some k, true)) u⟩
    · rw [calIn_iJ]
      exact ⟨hdom (sgnB c.sg, none) u, hdom (!sgnB c.sg, none) u⟩

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
