import CritFPTAS.SCB25V4Defs

/-!
# SC-B25 v4 node `dec_id4` (`combination.md:103`; port of the root `SCB25KN_dec_id` to Φ v4)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset
open CritFPTAS.SC.Phi

/-- Proof of node `dec_id4` (`combination.md:103`). -/
theorem dec_id4_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    {Dec : Type} [Fintype Dec] [DecidableEq Dec]
    (decOf : Finset (IRec2 d) → Finset (IRec2 d) → Dec) (wt Zd : Dec → ℂ)
    (hfib : ∀ D₀, ∑ R ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).pieceSet4 K t).powerset,
      ∑ D ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).nameSet4 K t).powerset,
        (if decOf R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) = wt D₀ * Zd D₀) :
    zDirB25V4 K P X Gn Vl w ρ η a u z v = ∑ D₀, wt D₀ * Zd D₀ := by
  set PS := ((mkIn4Pi K P X Gn Vl (piBare P)).pieceSet4 K t).powerset
  set NS := ((mkIn4Pi K P X Gn Vl (piBare P)).nameSet4 K t).powerset
  have hR : ∑ D₀, wt D₀ * Zd D₀ = ∑ R ∈ PS, ∑ D ∈ NS, termB25V4 K P X Gn Vl w ρ η a u z v R D := by
    calc ∑ D₀, wt D₀ * Zd D₀
        = ∑ D₀, ∑ R ∈ PS, ∑ D ∈ NS,
            (if decOf R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) :=
          Finset.sum_congr rfl fun D₀ _ => (hfib D₀).symm
      _ = ∑ R ∈ PS, ∑ D ∈ NS, ∑ D₀,
            (if decOf R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun R _ => Finset.sum_comm
      _ = ∑ R ∈ PS, ∑ D ∈ NS, termB25V4 K P X Gn Vl w ρ η a u z v R D := by
          simp [Finset.sum_ite_eq]
  rw [hR]
  unfold zDirB25V4 phiPolyW4
  rw [map_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold termB25V4
  split_ifs <;> simp

end CritFPTAS.SCB25
