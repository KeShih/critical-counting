import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Build
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_ChoiceSum

/-! The signed finite sum over a grouping. The last rearrangement adapts CA1V2_P7_alt_agy_R_K10_Group.lean:752–847 to the frozen valuation and Matrix.factor_eq. Source projection.md:134–169. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)

theorem sum_eq {w : Word d x.t} {r : Replay d x.t} {js : List (Option ℕ)}
    {bs : List (D4.Block d)} (H : Layout L.block.g r bs) (hi : Function.Injective (ridOf x r))
    (hgen : ∀ {W}, W ∈ MP.SWL L p x w (bs.map (D4.restrictTo L.block.g p.R r)) ↔
      MP.GenL p x w (bs.map (D4.restrictTo L.block.g p.R r)) W)
    (hprod : RowProduct hd L p x w r js bs)
    (hjs : js ∈ P7.images x w r.src (words r.work)) (σ : Finset x.V)
    (u φ : D8.Dart x → ℝ) :
    ((S6.preL L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map fun e =>
      if slotsOf x e = js then
        (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
          ∏ j : P7.Occ x e, rowAvg L p x w σ u φ e ((P7.ordered x e).get j)
      else 0).sum =
    GroupChoiceF L p x w (P7.slot0 hd) σ r js u φ bs := by
  classical
  let hs := bs.map (D4.restrictTo L.block.g p.R r)
  rw [S6.MP.sum_preL]
  let S_WL := (S6.MP.SWL L p x w hs).filter fun WL =>
    slotsOf x (S6.MP.place L x w WL) = js ∧
    (P7.Matrix.darts x (P7.matrixRows x (S6.MP.place L x w WL))).Nodup
  have hLHS : (∑ WL ∈ S6.MP.SWL L p x w hs,
      if slotsOf x (S6.MP.place L x w WL) = js then
        ((S6.MP.place L x w WL).map (P7.cycleSign x)).prod *
          P7.Matrix.factor L p x (P7.matrixRows x (S6.MP.place L x w WL)) *
          ∏ j : P7.Occ x (S6.MP.place L x w WL),
            rowAvg L p x w σ u φ (S6.MP.place L x w WL)
              ((P7.ordered x (S6.MP.place L x w WL)).get j)
      else 0) =
      ∑ WL ∈ S_WL,
        ((S6.MP.place L x w WL).map (P7.cycleSign x)).prod *
          P7.Matrix.factor L p x (P7.matrixRows x (S6.MP.place L x w WL)) *
          ∏ j : P7.Occ x (S6.MP.place L x w WL),
            rowAvg L p x w σ u φ (S6.MP.place L x w WL)
              ((P7.ordered x (S6.MP.place L x w WL)).get j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun WL _ => ?_
    by_cases hsl : slotsOf x (S6.MP.place L x w WL) = js
    · by_cases hnd : (P7.Matrix.darts x (P7.matrixRows x (S6.MP.place L x w WL))).Nodup
      · simp [hsl, hnd]
      · simp [hsl, hnd, P7.Matrix.factor_eq]
    · simp [hsl]
  let S_Ch := (univ : Finset (Σ c : Choice x w r js, Equiv.Perm (Jc x c))).filter fun a => GoodCh x bs a.1 a.2
  have hRHS : GroupChoiceF L p x w (P7.slot0 hd) σ r js u φ bs =
      ∑ a ∈ S_Ch,
        (((Equiv.Perm.sign a.2 : ℤ) : ℂ) * ((2 : ℂ) ^ (Jc x a.1).card)⁻¹) *
          ∏ k : Inc r, optVal L p x w (P7.slot0 hd) σ r u φ k (rowAt x w a.1 k) := by
    exact choice_sum L p x w (P7.slot0 hd) σ r js u φ bs
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (s := S_Ch) (t := S_WL) (fun a _ => buildWL hd L p x bs a.1 a.2) ?_ ?_ ?_ ?_
  · intro a ha
    have hp := build_props hd L p x H hi hgen hprod hjs σ u φ a.1 a.2 (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro a₁ _ a₂ _ heq
    exact build_inj hd L p x H hi a₁ a₂ heq
  · intro WL hWL
    obtain ⟨hSWL, hsl, hnd⟩ := Finset.mem_filter.mp hWL
    obtain ⟨c, π, hGood, rfl⟩ := build_surj hd L p x H hi hgen hSWL hsl hnd
    exact ⟨⟨c, π⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood⟩, rfl⟩
  · intro a ha
    have hp := build_props hd L p x H hi hgen hprod hjs σ u φ a.1 a.2 (Finset.mem_filter.mp ha).2
    exact congrArg₂ (fun z y : ℂ => z * y) hp.2.2.2.1.symm hp.2.2.2.2.symm

end CritFPTAS.CA1V2J.P7K.S6.G.CX
