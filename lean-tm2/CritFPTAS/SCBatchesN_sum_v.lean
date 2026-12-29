import CritFPTAS.SCBatchesBasic

/-!
# SC-BATCHES node [SUM-V] `sum_v`: proof (the frozen type `SumVStmt`)

Source: batches.md:116 "The sum of the squares of these bounds costs `C_BΣ_AV`"; transport §2
"`‖𝒮W‖_1≤C‖W‖_1` by reversal". No `may_assume` inputs.

Proof: `Σ_iV(x_i) ≤ mult·Σ_{z∈A}V(z)` (fibres of bounded size), `V ≤ V₀ + 𝒮W`,
`Σ_{z∈A}𝒮W(z) ≤ Σ_z𝒮W(z) ≤ C‖W‖₁` (`SCTransport.sop_l1`), and `Σ_AV₀ ≤ zL ≤ zBat` (`Θ ≥ 0`,
`pcN1a ≥ 1` from `SCPathCount.n1a`, `zTB2 ≥ 0`). Reused: `SCTransport.sop_l1`, `SCPathCount.n1a`,
`SCPos0.posE_nonneg`, `SCPos0.greenLen_nonneg`; Mathlib `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_le_sum_of_subset_of_nonneg`. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

lemma V0cut_nonneg {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCTransport.V0 G d (SCCutsPre.cutCharge G d) x := by
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y :=
    fun y => add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg' G d hd hdeg y)
  exact le_min zero_le_one (sop_nonneg' G d hg x)

/-- **[SUM-V]**. -/
theorem sum_v_proof {d : ℕ} (hd : 2 ≤ d) : SumVStmt d := by
  intro Kth mult hKth
  obtain ⟨Cs, hCs, HS⟩ := SCTransport.sop_l1 hd
  refine ⟨(mult : ℝ) * (1 + Cs), by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth W hW c0 Cj ι _ _ x hxA hmult
  set A := SCTransport.setA G Pth with hA
  have hVnn := fun z => Vc_nonneg' G d hd hdeg hW z
  -- fibres
  have h1 : ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := A) (g := x) (fun i _ => hxA i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ i ∈ univ.filter (fun i => x i = z), SCCutsPre.Vc G d W (x i) =
        ((univ.filter (fun i => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z) (hVnn z)
  -- `V ≤ V₀ + 𝒮W`
  have h2 : ∑ z ∈ A, SCCutsPre.Vc G d W z ≤
      ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + Cs * ∑ z, W z := by
    have hle : ∀ z, SCCutsPre.Vc G d W z ≤
        SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z := fun z => by
      unfold SCCutsPre.Vc SCTransport.Vfun; exact min_le_right _ _
    have hsop : ∑ z ∈ A, SCTransport.Sop G d W z ≤ ∑ z, SCTransport.Sop G d W z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => sop_nonneg' G d hW z)
    have hS := HS V G hdeg W hW
    calc ∑ z ∈ A, SCCutsPre.Vc G d W z
        ≤ ∑ z ∈ A, (SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z) :=
          Finset.sum_le_sum fun z _ => hle z
      _ = ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z +
            ∑ z ∈ A, SCTransport.Sop G d W z := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  -- `Σ_AV₀ ≤ zBat`
  have h3 : ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z ≤ zBat G d Kth c0 Cj Pth := by
    obtain ⟨cN, CN, hcN, HN⟩ := SCPathCount.n1a hd
    have e1 := (HN V G hdeg).1 Pth
    have e2 : 0 ≤ SCTransport.thetaDy G d Kth A := tsum_nonneg fun k => by positivity
    have e3 : 0 ≤ ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z :=
      Finset.sum_nonneg fun z _ => V0cut_nonneg hd G hdeg z
    have e4 : 0 ≤ ∑ v ∈ A, SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
      Finset.sum_nonneg fun v _ => by
        unfold SCTransportB.hFix
        exact Finset.sum_nonneg fun z _ => mul_nonneg
          (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
          (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)
    unfold zBat SCLarge.zL SCTransportB.zTB2 SCTransportB.zTB1
    rw [← hA]
    linarith
  have hW0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
  have hZ0 : 0 ≤ zBat G d Kth c0 Cj Pth :=
    le_trans (Finset.sum_nonneg fun z _ => V0cut_nonneg hd G hdeg z) h3
  have hm : (0 : ℝ) ≤ mult := Nat.cast_nonneg _
  calc ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := h1
    _ ≤ (mult : ℝ) * (zBat G d Kth c0 Cj Pth + Cs * ∑ z, W z) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
    _ ≤ (mult : ℝ) * (1 + Cs) * (zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hm
        nlinarith

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.sum_v_proof
