import CritFPTAS.MSADefs

/-!
# MS-A node N5 `acc_kit` (proof)

Frozen statement: `MSANodes.lean` (N5). Proof: the pattern of `fptasT_of_specs_v3V`
(`RQ1Final.lean:548`) at the constants `c` of `algorithmT_accuracy_v3V` (`:522`), with the
precision taken above the thresholds of `contactQ_spec_final` and `compressSpecTAtS_compressQS`
at the exposed constants `(a, CJ, ⌊C⌋₊)`, and the endpoint bound `runEndpointBoundT_v3V`
(`:147`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA

theorem acc_kit {d : ℕ} (hd : 2 ≤ d) (T : TabFamE d) {r : ℕ} (tab : LocalTable d r)
    {Km C a CJ : ℝ} (tp : TabParams) (hB : UADATBodyV hd tab Km C a CJ (tabsH T tp)) :
    ∃ K : MSAConsts d, K.tp = tp ∧ AccK T K ∧ BoundsK T K := by
  have ha : 0 < a := hB.2.2.1
  have hCJ : 0 ≤ CJ := hB.2.2.2.1
  obtain ⟨c, hK, hKb, hCg, hacc⟩ := algorithmT_accuracy_v3V hd tab (tabsH T tp) hB
  -- precision thresholds at the exposed constants
  obtain ⟨kθ₁, hI⟩ := ContactAsm.contactQ_spec_final hd tab
  obtain ⟨kθ₂, hS⟩ := CompC.compressSpecTAtS_compressQS (d := d) hd
  set kθ := max kθ₁ kθ₂ with hkθ
  obtain ⟨kp₁, hI'⟩ := hI kθ (le_max_left _ _) a CJ ⌊C⌋₊ ha hCJ
  obtain ⟨kp₂, kc₂, hS'⟩ := hS kθ (le_max_right _ _) a CJ ⌊C⌋₊ ha hCJ
  set p : Prec := ⟨kθ, max kp₁ kp₂, kc₂⟩ with hp
  have hci := (hI' (max kp₁ kp₂) kc₂ (le_max_left _ _)).1
  have hce := (hI' (max kp₁ kp₂) kc₂ (le_max_left _ _)).2
  have hcs := hS' (max kp₁ kp₂) kc₂ (le_max_right _ _) le_rfl
  set K : MSAConsts d := ⟨hd, r, tab, c, p, tp⟩ with hKdef
  -- the V3 specifications of the selector-wrapped procedures
  have hcp : CompressSpecTAt hd a CJ ⌊C⌋₊ (compressP T K) :=
    compressSpecTAt_of_S' hd (selC T K) hcs
  have hcI : ContactIntSpecTAt hd tab a CJ ⌊C⌋₊ (contactP T K) :=
    contactIntSpecTAt_of_E hci (selI T K)
  have hcE : ContactEndpointAt a CJ ⌊C⌋₊ (contactP T K) :=
    contactEndpointAt_of_E hce (selI T K)
  have hlo : LinOracleSpecCCP (LOPerc.lmoPerc (d := d)) := LOPerc.linOracleSpecCCP_lmoPerc_kla
  have hD : DampSpecT (DampQ.dampQ (d := d)) := DampQ.dampSpecT_dampQ hd
  refine ⟨K, rfl, ?_, hK, hKb, ?_, ?_, ?_⟩
  · intro V _ _ G _ nbl hnbl hnodup hdeg order hord hnd ε hε hε1
    exact hacc (compressP T K) LOPerc.lmoPerc (contactP T K) DampQ.dampQ hcp hlo hcI hD G nbl
      hnbl hnodup hdeg order hord hnd ε hε hε1
  · -- polynomial sizes (the proof of `fptasT_of_specs_v3V`)
    obtain ⟨cpF, hcpF⟩ := I5.exists_compressSpecT hd
    obtain ⟨ciF, hciF⟩ := I4.exists_contactIntSpecT hd tab
    have hloF := LOT.linOracleSpecT_linOracleMin (d := d)
    obtain ⟨D, hD'⟩ := run_size_polyTV hd tab (tabsH T tp) hB
      (SpecV3.compressSpecT_patchCP hd hcp hcpF) (SpecV3.linOracleSpecT_patchLO hlo hloF)
      (SpecV3.contactIntSpecT_patchCI (ciF := ciF) hd tab hcI hciF) c hK hKb hCg
    exact ⟨D, SpecV3.runPolyBoundT_patchV hd tab (tabsH T tp) hB c hK hKb hcp hcpF hlo hloF hcI
      hD'⟩
  · exact SpecV3.runEndpointBoundT_v3V hd tab (tabsH T tp) hB hcp hlo hcI hcE c hK hKb hCg
  · refine ⟨C, a, CJ, fun V _ _ P Dp q hq hq2 hsand t => ?_⟩
    have hq2' : (q : ℝ) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
      exact_mod_cast hq2
    have h := (hB.2.2.2.2.2 V P Dp (q : ℝ) (by exact_mod_cast hq) hq2' hsand).1 t
    beta_reduce at h
    rwa [tabsH_cast] at h

end CritFPTAS.MSA.N
