import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteDN_bb_backbone

/-! # ConcreteEU4 node proof: `n15_of_muC` (lifts `StopPerLevelN15MuC` to `jointLaw2` via `kl_lift_jointLaw2`) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsSrc bbOf bv sysOf)

private lemma bv_occSet {V : Type} [Fintype V] [DecidableEq V] (σ : V → Bool) :
    bv (SCProb.occSet σ) = σ := by
  funext u; simp [bv, SCProb.occSet]

private lemma occSet_bv {V : Type} [Fintype V] [DecidableEq V] (I : Finset V) :
    SCProb.occSet (bv I) = I := by
  ext u; simp [bv, SCProb.occSet]

/-- **Node 7 (`n15_of_muC`)**: lifts `StopPerLevelN15MuC` (on `muC P.GS d` with `zN5`) to `N15Iface(obs)`
and `N15Iface(presU5)` on `jointLaw2` with `zWord P Zfam`, via `kl_lift_jointLaw2`, `StopRowsGeom`, and
`StopEllOnS`. -/
theorem n15_of_muC_proof {d : ℕ} : N15OfMuCStmt d := by
  intro hKL c Cm Cp rc Zfam hC15 hZdom V _ _ t P w hw K X τ src hGeom hEllS hN15Mu
  obtain ⟨hRowOK, _, _, hJIn, _⟩ := hGeom
  obtain ⟨_, hbbList⟩ := ConcreteD.N.bb_backbone_proof P w hw
  have hZle : SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) ≤ Probe2A5.zWord P Zfam w := by
    rw [hbbList]; exact hZdom V P.GS P.GS_degree_le (SCGreen.barePath P w).reverse
  set S := sysOf P.GS (bbOf P w) t Cm Cp c.M c.Nst src
  have hdt_eq : ∀ y r (p : Finset V × Finset V),
      S.dt y r p = S.dt y r (∅, SCProb.occSet (bv p.2)) := fun y r p => by
    simp [SCStops.Sys.dt, S, sysOf, occSet_bv]
  have hell_eq : ∀ i g (p : Finset V × Finset V),
      S.ell i g p = S.ell i g (∅, SCProb.occSet (bv p.2)) := fun i g p => by
    simp [S, sysOf, occSet_bv]
  have hterm_eq : ∀ i g y r (p : Finset V × Finset V),
      S.Ay i g y r p ^ 2 + |S.Ey i y r p| =
        S.Ay i g y r (∅, SCProb.occSet (bv p.2)) ^ 2 + |S.Ey i y r (∅, SCProb.occSet (bv p.2))| := by
    intro i g y r p
    unfold SCStops.Sys.Ay SCStops.Sys.Ey
    rw [hdt_eq y r p, hell_eq i g p]
  have hterm_loc : ∀ i g y r, y.1 = i → y.2 ∈ (src.rows.T i).S →
      ∀ σ : V → Bool,
        S.Ay i g y r (∅, SCProb.occSet σ) ^ 2 + |S.Ey i y r (∅, SCProb.occSet σ)| =
          S.Ay i g y r (∅, SCProb.occSet (ConcreteD4.restrictS4 P.S σ)) ^ 2 +
            |S.Ey i y r (∅, SCProb.occSet (ConcreteD4.restrictS4 P.S σ))| := by
    intro i g y r hy1 hy2 σ
    have hdt_loc : S.dt y r (∅, SCProb.occSet σ) =
        S.dt y r (∅, SCProb.occSet (ConcreteD4.restrictS4 P.S σ)) := by
      unfold SCStops.Sys.dt
      dsimp only [S, sysOf]
      rw [bv_occSet, bv_occSet, hy1]
      rw [hKL.2 P w src.rows i (hRowOK i) y.2 hy2 r σ,
          hKL.2 P w src.rows i (hRowOK i) y.2 hy2 (r + 1) σ]
    have hell_loc : S.ell i g (∅, SCProb.occSet σ) =
        S.ell i g (∅, SCProb.occSet (ConcreteD4.restrictS4 P.S σ)) := by
      dsimp only [S, sysOf]
      rw [bv_occSet, bv_occSet, hEllS.1 i g σ]
    unfold SCStops.Sys.Ay SCStops.Sys.Ey
    rw [hdt_loc, hell_loc]
  refine ⟨?_, ?_⟩
  · intro k g r hg hr ν hν
    obtain ⟨νB, hνB, hkl, hexp⟩ := hKL.1 K P X τ ν hν
    let f : (V → Bool) → ℝ := fun σ =>
      ∑ i ∈ univ.filter (fun i => S.win i = k), ∑ y ∈ S.obs i g,
        (S.Ay i g y r (∅, SCProb.occSet σ) ^ 2 + |S.Ey i y r (∅, SCProb.occSet σ)|)
    have hfloc : ∀ σ, f σ = f (ConcreteD4.restrictS4 P.S σ) := fun σ =>
      sum_congr rfl fun i _ => sum_congr rfl fun y hy => by
        dsimp only [S, sysOf] at hy
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
        exact hterm_loc i g (i, u) r rfl (mem_filter.1 hu).1 σ
    have hlhs : ∑ p, ν p * ∑ i ∈ univ.filter (fun i => S.win i = k), ∑ y ∈ S.obs i g,
          (S.Ay i g y r p ^ 2 + |S.Ey i y r p|) = ∑ σ, νB σ * f σ := by
      rw [← hexp f hfloc]
      refine sum_congr rfl fun p _ => congrArg (ν p * ·)
        (sum_congr rfl fun i _ => sum_congr rfl fun y _ => hterm_eq i g y r p)
    rw [hlhs]
    calc ∑ σ, νB σ * f σ
        ≤ c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
            (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl νB (SCCutsPre.muC P.GS d)) :=
          hN15Mu.1 k g r hg hr νB hνB
      _ ≤ c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
            (Probe2A5.zWord P Zfam w + SCProb.kl ν (SCB26.jointLaw2 K P X τ)) := by
          gcongr
  · intro k g r hg hr ν hν
    obtain ⟨νB, hνB, hkl, hexp⟩ := hKL.1 K P X τ ν hν
    let f : (V → Bool) → ℝ := fun σ =>
      ∑ i ∈ univ.filter (fun i => S.win i = k), ∑ y ∈ S.presU5 i g,
        (S.Ay i g y r (∅, SCProb.occSet σ) ^ 2 + |S.Ey i y r (∅, SCProb.occSet σ)|)
    have hfloc : ∀ σ, f σ = f (ConcreteD4.restrictS4 P.S σ) := fun σ =>
      sum_congr rfl fun i _ => sum_congr rfl fun y hy => by
        unfold SCStops.Sys.presU5 at hy
        split_ifs at hy with hgap
        · have hJ := hJIn i g hgap y hy
          exact hterm_loc i g y r hJ.1 hJ.2.1 σ
        · exact absurd hy (notMem_empty _)
    have hlhs : ∑ p, ν p * ∑ i ∈ univ.filter (fun i => S.win i = k), ∑ y ∈ S.presU5 i g,
          (S.Ay i g y r p ^ 2 + |S.Ey i y r p|) = ∑ σ, νB σ * f σ := by
      rw [← hexp f hfloc]
      refine sum_congr rfl fun p _ => congrArg (ν p * ·)
        (sum_congr rfl fun i _ => sum_congr rfl fun y _ => hterm_eq i g y r p)
    rw [hlhs]
    calc ∑ σ, νB σ * f σ
        ≤ c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
            (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl νB (SCCutsPre.muC P.GS d)) :=
          hN15Mu.2 k g r hg hr νB hνB
      _ ≤ c.C15 * Real.exp (c.Cg * g) * Real.exp (-(c.κN * r)) *
            (Probe2A5.zWord P Zfam w + SCProb.kl ν (SCB26.jointLaw2 K P X τ)) := by
          gcongr

end CritFPTAS.ConcreteEU4.N
