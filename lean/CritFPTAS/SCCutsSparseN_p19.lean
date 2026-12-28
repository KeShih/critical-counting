import CritFPTAS.SCCutsSparseAsm
import CritFPTAS.SCCutsPreLemmas

/-!
# CUTS-SPARSE node [P19]: PROVED

`theorem N.p19_proof (hd) (h4c : SCCutsPre.P4ChargeStmt d) : P19Stmt d`, the exact frozen type of the
node `N.p19` (`SCCutsSparseNodes.lean`), with the same `may_assume` input (CUTS-PRE [P4-CHARGE]).
Imports only `SCCutsSparseAsm` (sorry-free), `SCCutsPreLemmas` (frozen, sorry-free) and root modules.

Source (cuts.md:240–244): "For any fixed `b_0>0`, choosing `δ>0` sufficiently small gives
`Σ_Re^{−b_0R}N_R≤CB`, since `V(x_i)≥d^{−r_{x_i}}>d^{−2δR}`."

Proof. `δ₀ = b₀/(2 log d)`. For a row with `r_{x_i} < δn_i`: `n_i < 2R_i`, so `r_{x_i} ≤ 2δR_i` and
`e^{−b₀R_i} ≤ d^{−r_{x_i}} ≤ V(x_i)` (`SCCutsPre.inv_pow_rIdx_le`). Summing, bounded multiplicity
and `V ≤ V₀ + 𝒮W`, `Σ𝒮W ≤ CΣW = CΣ_iV_i` (`SCTransport.v_bundle`, with the charge bounds of
[P4-CHARGE]) give `Σ e^{−b₀R_i} ≤ mC(Σ_AV₀ + Σ_iV_i)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

theorem p19_proof {d : ℕ} (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d) : P19Stmt d := by
  intro b₀ hb₀
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  refine ⟨b₀ / (2 * Real.log d), by positivity, fun δ hδ hδle m => ?_⟩
  obtain ⟨Ch, hCh, HC⟩ := h4c
  obtain ⟨Cv, hCv, Hv⟩ := SCTransport.v_bundle hd Ch
  refine ⟨m * Cv, by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ F hxA hmult hVpos
  obtain ⟨hb, hG, -⟩ := HC V G hdeg
  set W := rowW F with hW
  have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.sum_nonneg fun i _ => (hVpos i).le
  obtain ⟨hVf, -, -, hSop⟩ := Hv V G hdeg (SCCutsPre.cutCharge G d) hb hG W hW0
  have hδ2 : 2 * δ * Real.log d ≤ b₀ := by
    have := mul_le_mul_of_nonneg_right hδle (by positivity : (0 : ℝ) ≤ 2 * Real.log d)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  -- each sparse row is charged by `V(x_i)`
  have hrow : ∀ i ∈ nonComp G d δ F, Real.exp (-(b₀ * (F.R i : ℝ))) ≤ SCCutsPre.Vc G d W (F.x i) := by
    intro i hi
    classical
    simp only [nonComp, Finset.mem_filter] at hi
    have hlt : (SCCutsPre.rx G d W (F.x i) : ℝ) < δ * (F.n i : ℝ) := by
      have := hi.2; unfold SCCutsPre.Comparable at this; exact lt_of_not_ge this
    have hn2 : F.n i < 2 * F.R i := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (F.n i)
      unfold CutRows.R SCCutsPre.dyScale; rw [pow_succ] at this; omega
    have hn2' : (F.n i : ℝ) ≤ 2 * (F.R i : ℝ) := by exact_mod_cast hn2.le
    have hr : (SCCutsPre.rx G d W (F.x i) : ℝ) ≤ 2 * δ * (F.R i : ℝ) := by nlinarith
    have hVc : 0 < SCCutsPre.Vc G d W (F.x i) := (hVf (F.x i)).1
    have h1 := SCCutsPre.inv_pow_rIdx_le hd hVc
    have h2 : ((d : ℝ)⁻¹) ^ SCTransport.rIdx d (SCCutsPre.Vc G d W (F.x i)) =
        Real.exp (-((SCCutsPre.rx G d W (F.x i) : ℝ) * Real.log d)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((d : ℝ)⁻¹) ^ SCTransport.rIdx d
        (SCCutsPre.Vc G d W (F.x i))), Real.log_pow, Real.log_inv]
      unfold SCCutsPre.rx
      ring_nf
    refine le_trans ?_ h1
    rw [h2]
    refine Real.exp_le_exp.2 ?_
    have hR0 : (0 : ℝ) ≤ F.R i := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hr hlog.le, mul_le_mul_of_nonneg_right hδ2 hR0]
  -- `V ≤ V₀ + 𝒮W`
  have hVle : ∀ z, SCCutsPre.Vc G d W z ≤ SCCutsPre.V0c G d z + SCTransport.Sop G d W z :=
    fun z => min_le_right _ _
  have hSop0 : ∀ z, 0 ≤ SCTransport.Sop G d W z := fun z => by
    unfold SCTransport.Sop
    exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l z y) (hW0 y))
  have hVc0 : ∀ z, 0 ≤ SCCutsPre.Vc G d W z := fun z => (hVf z).1.le
  -- bounded multiplicity
  have hmaps : ((univ : Finset ι) : Set ι).MapsTo F.x A := fun i _ => hxA i
  have hfib : ∑ i, SCCutsPre.Vc G d W (F.x i) ≤ (m : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ i ∈ univ.filter (fun i => F.x i = z), SCCutsPre.Vc G d W (F.x i) =
        ((univ.filter (fun i => F.x i = z)).card : ℝ) * SCCutsPre.Vc G d W z := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
        nsmul_eq_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z) (hVc0 z)
  have hWsum : ∑ z, W z = ∑ i, F.Vi i := by
    rw [hW]; unfold rowW
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (F.x i)) _
  have hA : ∑ z ∈ A, SCCutsPre.Vc G d W z ≤ ∑ z ∈ A, SCCutsPre.V0c G d z + Cv * ∑ i, F.Vi i := by
    calc ∑ z ∈ A, SCCutsPre.Vc G d W z ≤ ∑ z ∈ A, (SCCutsPre.V0c G d z + SCTransport.Sop G d W z) :=
          Finset.sum_le_sum fun z _ => hVle z
      _ = ∑ z ∈ A, SCCutsPre.V0c G d z + ∑ z ∈ A, SCTransport.Sop G d W z := Finset.sum_add_distrib
      _ ≤ ∑ z ∈ A, SCCutsPre.V0c G d z + ∑ z, SCTransport.Sop G d W z := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun z _ _ => hSop0 z) (f := SCTransport.Sop G d W)
          linarith
      _ ≤ ∑ z ∈ A, SCCutsPre.V0c G d z + Cv * ∑ i, F.Vi i := by rw [← hWsum]; linarith [hSop]
  have hV0A : 0 ≤ ∑ z ∈ A, SCCutsPre.V0c G d z :=
    Finset.sum_nonneg fun z _ => (V0c_pos G hd ⟨Ch, hCh, HC⟩ hdeg z).le
  have hVs : 0 ≤ ∑ i, F.Vi i := Finset.sum_nonneg fun i _ => (hVpos i).le
  calc ∑ i ∈ nonComp G d δ F, Real.exp (-(b₀ * (F.R i : ℝ)))
      ≤ ∑ i ∈ nonComp G d δ F, SCCutsPre.Vc G d W (F.x i) := Finset.sum_le_sum hrow
    _ ≤ ∑ i, SCCutsPre.Vc G d W (F.x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hVc0 _
    _ ≤ (m : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := hfib
    _ ≤ (m : ℝ) * (∑ z ∈ A, SCCutsPre.V0c G d z + Cv * ∑ i, F.Vi i) :=
        mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * (Cv * (∑ z ∈ A, SCCutsPre.V0c G d z + ∑ i, F.Vi i)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
        nlinarith
    _ = (m : ℝ) * Cv * (∑ v ∈ A, SCCutsPre.V0c G d v + ∑ i, F.Vi i) := by ring

/-- The proof has exactly the frozen type of the node. -/
example {d : ℕ} (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d) :
    P19Stmt d = type_of% (p19_proof hd h4c) := rfl

end CritFPTAS.SCCutsSparse.N
