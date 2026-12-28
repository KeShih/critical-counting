import CritFPTAS.SCB25KDefs

/-!
# SC-B25 K-layer node `dec_id` (`combination.md:103`; `KIDDefs.lean:181`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset
open CritFPTAS.SC.Phi

/-- Proof of node `dec_id` (`combination.md:103`). -/
theorem dec_id_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid K X.toV2)
    (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    {Dec : Type} [Fintype Dec] [DecidableEq Dec]
    (decOf : Finset (IRec2 d) → Finset (IRec2 d) → Dec) (wt Zd : Dec → ℂ)
    (hfib : ∀ D₀, ∑ R ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.pieceSet K t).powerset,
      ∑ D ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.nameSet K t).powerset,
        (if decOf R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) = wt D₀ * Zd D₀) :
    zDirB25 K P X Gn Vl w ρ η a u z v = ∑ D₀, wt D₀ * Zd D₀ := by
  set PS := ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.pieceSet K t).powerset
  set NS := ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.nameSet K t).powerset
  have hR : ∑ D₀, wt D₀ * Zd D₀ = ∑ R ∈ PS, ∑ D ∈ NS, termB25 K P X Gn Vl w ρ η a u z v R D := by
    calc ∑ D₀, wt D₀ * Zd D₀
        = ∑ D₀, ∑ R ∈ PS, ∑ D ∈ NS,
            (if decOf R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) :=
          Finset.sum_congr rfl fun D₀ _ => (hfib D₀).symm
      _ = ∑ R ∈ PS, ∑ D ∈ NS, ∑ D₀,
            (if decOf R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun R _ => Finset.sum_comm
      _ = ∑ R ∈ PS, ∑ D ∈ NS, termB25 K P X Gn Vl w ρ η a u z v R D := by
          simp [Finset.sum_ite_eq]
  rw [hR]
  unfold zDirB25 SC.KID.phiPolyW3
  rw [map_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold termB25
  split_ifs <;> simp

end CritFPTAS.SCB25
