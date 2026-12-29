import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCLargeFinal
import CritFPTAS.SCTransportFinal

/-!
# CUTS-UL node `sum_v_le_zbat` (proved leaf node)

Proves `SumVBatStmt d` (`proof/cuts.md:117`): `Σ_{z ∈ A} V(z)` and `Σ_i V(x_i)` are bounded by
`C * (zBat + ‖W‖₁)` for rows in `A = setA G Pth` with bounded multiplicity `mult`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Bound `Σ_A V` and `Σ_i V(x_i)` by `C(zBat + ‖W‖₁)` (`proof/cuts.md:117`). -/
theorem sum_v_le_zbat_proof {d : ℕ} (hd : 2 ≤ d) : SumVBatStmt d := by
  intro Kth mult hKth
  obtain ⟨Cl, hCl, Hsop⟩ := SCTransport.sop_l1 hd
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  set C : ℝ := max 1 (mult : ℝ) * (1 + Cl) with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth W hW c0 Cj ι _ _ x hroot hmult
  have hcc0 : ∀ v, 0 ≤ SCCutsPre.cutCharge G d v := fun v => (hchg V G hdeg).1 v |>.1
  have hθ0 : 0 ≤ SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) :=
    SCLarge.thetaDy_nonneg' G d Kth (SCTransport.setA G Pth)
  have hV0_nn : ∀ v, 0 ≤ SCCutsPre.V0c G d v := fun v => SCLarge.V0_nonneg' G d hcc0 v
  have hSop_nn : ∀ v, 0 ≤ SCTransport.Sop G d W v := fun v =>
    Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l v y) (hW y))
  have hhFix_nn : 0 ≤ ∑ v ∈ SCTransport.setA G Pth,
      SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
        (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)
  have hzTB2_nn : 0 ≤ SCTransportB.zTB2 G d Kth c0 Cj (SCCutsPre.cutCharge G d) Pth := by
    unfold SCTransportB.zTB2 SCTransportB.zTB1
    have hsumV0 : 0 ≤ ∑ v ∈ SCTransport.setA G Pth, SCTransport.V0 G d (SCCutsPre.cutCharge G d) v :=
      Finset.sum_nonneg fun v _ => hV0_nn v
    linarith
  have hN1_nn : 0 ≤ SCPathCount.pcN1a d V G Pth := by
    obtain ⟨_, _, _, hN1⟩ := SCPathCount.n1a hd
    linarith [(hN1 V G hdeg).1 Pth]
  have hV0_le_zBat : ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.V0c G d z ≤
      SCBatches.zBat G d Kth c0 Cj Pth := by
    unfold SCBatches.zBat SCLarge.zL SCCutsPre.V0c
    linarith
  have hSop_sum : ∑ z ∈ SCTransport.setA G Pth, SCTransport.Sop G d W z ≤ Cl * ∑ z, W z := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => hSop_nn z).trans (Hsop V G hdeg W hW)
  have hVc_le : ∀ z, SCCutsPre.Vc G d W z ≤ SCCutsPre.V0c G d z + SCTransport.Sop G d W z :=
    fun z => min_le_right _ _
  have hsumA_raw : ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z ≤
      (1 + Cl) * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
    have h1 : ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z ≤
        (∑ z ∈ SCTransport.setA G Pth, SCCutsPre.V0c G d z) +
          ∑ z ∈ SCTransport.setA G Pth, SCTransport.Sop G d W z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => hVc_le z
    have hzBat0 : 0 ≤ SCBatches.zBat G d Kth c0 Cj Pth :=
      (Finset.sum_nonneg fun z _ => hV0_nn z).trans hV0_le_zBat
    have hWsum0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
    nlinarith
  have hsumA_nn : 0 ≤ ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z :=
    Finset.sum_nonneg fun z _ => (SCCutsPre.Vc_pos hd V G hdeg W hW z).le
  have hsumA : ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z ≤
      C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
    have h1 : 1 ≤ max 1 (mult : ℝ) := le_max_left _ _
    have h2 : 0 ≤ (1 + Cl) * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z) :=
      hsumA_nn.trans hsumA_raw
    rw [hCdef, mul_assoc]
    nlinarith
  have hsumi : ∑ i, SCCutsPre.Vc G d W (x i) ≤
      C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
    have hfib : ∑ i : ι, SCCutsPre.Vc G d W (x i) =
        ∑ z ∈ SCTransport.setA G Pth,
          ((univ.filter (fun i : ι => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := SCTransport.setA G Pth) (g := x)
        (fun i _ => hroot i)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hcongr : ∑ i ∈ univ.filter (fun i : ι => x i = z), SCCutsPre.Vc G d W (x i) =
          ∑ _i ∈ univ.filter (fun i : ι => x i = z), SCCutsPre.Vc G d W z :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hle_m : ∑ z ∈ SCTransport.setA G Pth,
          ((univ.filter (fun i : ι => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z ≤
        (mult : ℝ) * ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmult z) (SCCutsPre.Vc_pos hd V G hdeg W hW z).le
    calc ∑ z ∈ SCTransport.setA G Pth,
          ((univ.filter (fun i : ι => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z
        ≤ (mult : ℝ) * ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z := hle_m
      _ ≤ max 1 (mult : ℝ) * ∑ z ∈ SCTransport.setA G Pth, SCCutsPre.Vc G d W z :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsumA_nn
      _ ≤ max 1 (mult : ℝ) * ((1 + Cl) * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z)) :=
          mul_le_mul_of_nonneg_left hsumA_raw (by positivity)
      _ = C * (SCBatches.zBat G d Kth c0 Cj Pth + ∑ z, W z) := by rw [hCdef]; ring
  exact ⟨hsumA, hsumi⟩

end CritFPTAS.SCCutsUL.N
