import CritFPTAS.GeomG37Defs
import CritFPTAS.SCHrelN_nonvacuous
import CritFPTAS.SCHrelN_nonvacuous_sh

/-!
# F7a node `g37_nonvacuous` (`LOCAL_WORKFLOW.md` §2)

Proves `CritFPTAS.GeomG37.N.g37_nonvacuous_proof` (sorry-free), matching `GeomG37Nodes.lean:125`
verbatim. Never imports `GeomG37Nodes`.

Reuses the root `FFacts 1 2 3` filter records `SC.Hrel.N.nvX` and `SC.Hrel.N.nvsX` on `Fin 11`
(both have max degree `3 ≤ d + 1` for every `d ≥ 2`) to construct simultaneous positive witnesses
of `UnPair`, `ShPair`, `LoopCycle`, and `LongCycle`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37
open CritFPTAS.SC.Hrel.N (nvG nvsG nvX nvsX nvv nvX_ffacts nvsX_ffacts)

private local instance : DecidableRel nvX.G.Adj := fun a b =>
  (inferInstance : Decidable (nvG.Adj a b))

private lemma nvG_deg_le3 : ∀ u : Fin 11, nvG.degree u ≤ 3 := by decide
private lemma nvsG_deg_le3 : ∀ u : Fin 11, nvsG.degree u ≤ 3 := by decide

private lemma jcap_one_mem {V : Type} [Fintype V] [DecidableEq V] (X : SC.Phi.Filter.FGeom V)
    {Cm Cdisp i : ℕ} (hCm : 1 ≤ Cm) (hi : i ≤ X.N) :
    i ∈ SCGeom.Jcap X Cm Cdisp 1 := by
  classical
  unfold SCGeom.Jcap
  rw [mem_filter, mem_range]
  refine ⟨Nat.lt_succ_of_le hi, ?_⟩
  unfold SC.Phi.Geo3.capHi Probe3LEVELS.capH
  have h1 : ((1 - Cdisp : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast Nat.sub_le 1 Cdisp
  have hC : (1 : ℕ∞) ≤ (Cm : ℕ∞) := by exact_mod_cast hCm
  calc ((1 - Cdisp : ℕ) : ℕ∞) ≤ 1 := h1
    _ = 1 * 1 := (one_mul 1).symm
    _ ≤ (Cm : ℕ∞) * (1 + SC.Phi.Geo3.aMinus X.G X.v i) := mul_le_mul' hC le_self_add

private lemma hext_unit_len1 {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {Cext : ℝ} (hCext : 1 ≤ Cext) (a : List V) (hlen : a.length = 2) :
    SC.Hrel.HExt d Cext (fun _ : Unit => a) (fun _ : Unit => ((d : ℝ)⁻¹)) := by
  classical
  intro Q p hQp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  rcases p with _ | _ | p
  · simp only [pow_zero, mul_one]
    calc ∑ _x ∈ univ.filter (fun _ : Unit => Q <+: a), ((d : ℝ)⁻¹)
        ≤ ∑ _x : Unit, ((d : ℝ)⁻¹) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = (d : ℝ)⁻¹ := by simp
      _ ≤ 1 := hinv1
      _ ≤ Cext := hCext
  · simp only [Nat.zero_add, pow_one]
    calc ∑ _x ∈ univ.filter (fun _ : Unit => Q <+: a), ((d : ℝ)⁻¹)
        ≤ ∑ _x : Unit, ((d : ℝ)⁻¹) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = (d : ℝ)⁻¹ := by simp
      _ ≤ Cext * (d : ℝ)⁻¹ := le_mul_of_one_le_left (by positivity) hCext
  · have hemp : univ.filter (fun _ : Unit => Q <+: a) = ∅ := by
      rw [filter_eq_empty_iff]
      intro _ _ hpre
      have := hpre.length_le
      omega
    rw [hemp, sum_empty]
    positivity

private lemma nv_arm3 : SC.Hrel.IsArm nvX 3 [nvv 3, 10] ∧ ([nvv 3, 10] : List (Fin 11)).length = 2 := by
  refine ⟨⟨rfl, by decide, ?_, fun _ => by decide⟩, rfl⟩
  rw [List.isChain_cons_cons]
  exact ⟨by decide, List.isChain_singleton _⟩

private lemma nv_arm6 : SC.Hrel.IsArm nvX 6 [nvv 6, 10] ∧ ([nvv 6, 10] : List (Fin 11)).length = 2 := by
  refine ⟨⟨rfl, by decide, ?_, fun _ => by decide⟩, rfl⟩
  rw [List.isChain_cons_cons]
  exact ⟨by decide, List.isChain_singleton _⟩

private lemma nvs_arm3 : SC.Hrel.IsArm nvsX 3 [nvv 3, 10] ∧ ([nvv 3, 10] : List (Fin 11)).length = 2 := by
  refine ⟨⟨rfl, by decide, ?_, fun _ => by decide⟩, rfl⟩
  rw [List.isChain_cons_cons]
  exact ⟨by decide, List.isChain_singleton _⟩

private lemma nv_relUn {D0 : ℕ} (hD0 : 1 ≤ D0) :
    SC.Hrel.RelUn nvX D0 3 [nvv 3, 10] 6 [nvv 6, 10] := by
  left
  refine ⟨by norm_num, by decide, rfl, rfl,
    ⟨[10], ⟨by decide, List.isChain_singleton _⟩, rfl, rfl, by simp⟩,
    1, 1, [10], by norm_num, by norm_num, ⟨by decide, List.isChain_singleton _⟩, rfl, rfl,
    by simp, ?_, ?_⟩
  · have hsp : SC.Phi.Filter.splice [nvv 3, 10] [10] [nvv 6, 10] 1 1 = [nvv 3, 10, nvv 6] := by
      decide
    rw [hsp]
    refine ⟨by decide, by decide, ?_⟩
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨by decide, by decide, List.isChain_singleton _⟩
  · decide

private lemma nvs_g3Sh {D0 : ℕ} (hD0 : 1 ≤ D0) :
    SC.Hrel.G3Sh nvsX D0 3 5 [nvv 3, 10] := by
  refine ⟨by change 3 ≤ 9; norm_num, by change 5 ≤ 9; norm_num, nvs_arm3.1,
    ⟨[nvv 5, 10], 10, ⟨rfl, by decide, ?_, by simp; omega, fun _ => by decide, fun _ => by decide⟩,
      rfl, by simp⟩, ?_⟩
  · rw [List.isChain_cons_cons]
    exact ⟨by decide, List.isChain_singleton _⟩
  · have hnr : SC.Phi.Filter.natRun nvsX.v nvsX.N 3 [nvv 3, 10] = 0 := by
      unfold SC.Phi.Filter.natRun
      simp only [nvsX]
      decide
    rw [hnr]; norm_num

/-- **Node `g37_nonvacuous`** (`GeomG37Nodes.lean:125`, verbatim type). -/
theorem g37_nonvacuous_proof {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hCf : 1 ≤ θ.Cf) (hCb : 1 ≤ θ.Cb)
    (hBddQ11 : BddAbove (g3RatioSet d Cm θ 1 1))
    (hBddQ10 : BddAbove (g3RatioSet d Cm θ 1 0))
    (hBddF1 : BddAbove (g7RatioSet d Cm θ 1 1 0))
    (hBddF2 : BddAbove (g7RatioSet d Cm θ 2 1 1)) :
    0 < g3Q d Cm θ 1 1 ∧ 0 < g3Q d Cm θ 1 0 ∧
      0 < g7F d Cm θ 1 1 0 ∧ 0 < g7F d Cm θ 2 1 1 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hdeg_nv : ∀ u : Fin 11, nvX.G.degree u ≤ d + 1 := fun u => by
    have h3 : nvX.G.degree u ≤ 3 := nvG_deg_le3 u
    omega
  have hdeg_nvs : ∀ u : Fin 11, nvsX.G.degree u ≤ d + 1 := fun u => by
    have h3 : nvsX.G.degree u ≤ 3 := nvsG_deg_le3 u
    omega
  have hbb_nv : SCLevels.IsBackbone nvX.G nvX.v nvX.N :=
    ⟨nvX_ffacts.path_adj, nvX_ffacts.path_inj⟩
  have hbb_nvs : SCLevels.IsBackbone nvsX.G nvsX.v nvsX.N :=
    ⟨nvsX_ffacts.path_adj, nvsX_ffacts.path_inj⟩
  have hZ_nv := zG_pos hd nvX hdeg_nv
  have hZ_nvs := zG_pos hd nvsX hdeg_nvs
  -- 1. UnPair witness (`g3Q d Cm θ 1 1 > 0`).
  let uUn : UnPair d Cm θ 1 1 :=
    { V := Fin 11, X := nvX, hdeg := hdeg_nv, hbb := hbb_nv, Λ₁ := Unit, Λ₂ := Unit,
      ipos₁ := fun _ => 3, arm₁ := fun _ => [nvv 3, 10], μ₁ := fun _ => ((d : ℝ)⁻¹),
      ipos₂ := fun _ => 6, arm₂ := fun _ => [nvv 6, 10], μ₂ := fun _ => ((d : ℝ)⁻¹),
      Aker := fun _ _ => 1, hμ₁ := fun _ => by positivity, hμ₂ := fun _ => by positivity,
      hAker0 := fun _ _ => zero_le_one, hAkerSup := fun _ _ => hCsup,
      harm₁ := fun _ => nv_arm3, harm₂ := fun _ => nv_arm6,
      hcap₁ := fun _ => jcap_one_mem nvX hCm (by decide),
      hcap₂ := fun _ => jcap_one_mem nvX hCm (by decide),
      hext₁ := hext_unit_len1 hd hCext [nvv 3, 10] rfl,
      hext₂ := hext_unit_len1 hd hCext [nvv 6, 10] rfl,
      hsupp := fun _ _ _ => nv_relUn hD0 }
  have hUnPos : 0 < uUn.ratio := by
    apply div_pos _ hZ_nv
    have hP36 : uUn.P 3 6 = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by
      unfold UnPair.P; simp [uUn]
    have hrow3 : (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ≤ ∑ j ∈ range (nvX.N + 1), uUn.P 3 j := by
      rw [← hP36]
      exact Finset.single_le_sum (fun j _ => uUn.P_nonneg 3 j) (mem_range.2 (by decide))
    have hsq3 : ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 ≤
        ∑ i ∈ range (nvX.N + 1), (∑ j ∈ range (nvX.N + 1), uUn.P i j) ^ 2 := by
      calc ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 ≤ (∑ j ∈ range (nvX.N + 1), uUn.P 3 j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hrow3 2
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => (∑ j ∈ range (nvX.N + 1), uUn.P i j) ^ 2)
            (fun i _ => sq_nonneg _) (mem_range.2 (show 3 < nvX.N + 1 by decide))
    have hpos : 0 < ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 := by positivity
    unfold UnPair.sqSum
    have h2 : 0 ≤ ∑ j ∈ range (nvX.N + 1), (∑ i ∈ range (nvX.N + 1), uUn.P i j) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- 2. ShPair witness (`g3Q d Cm θ 1 0 > 0`).
  let uSh : ShPair d Cm θ 1 :=
    { V := Fin 11, X := nvsX, hdeg := hdeg_nvs, hbb := hbb_nvs, Λ₁ := Unit, Λ₂ := Unit,
      ipos₁ := fun _ => 3, arm₁ := fun _ => [nvv 3, 10], μ₁ := fun _ => ((d : ℝ)⁻¹),
      k₂ := fun _ => 5, μ₂ := fun _ => 1, Aker := fun _ _ => 1,
      hμ₁ := fun _ => by positivity, hμ₂ := fun _ => zero_le_one,
      hAker0 := fun _ _ => zero_le_one, hAkerSup := fun _ _ => hCsup,
      harm₁ := fun _ => nvs_arm3,
      hcap₁ := fun _ => jcap_one_mem nvsX hCm (by decide),
      hext₁ := hext_unit_len1 hd hCext [nvv 3, 10] rfl,
      hpiv₂ := fun k => by
        calc ∑ _y ∈ univ.filter (fun _ : Unit => (5 : ℕ) = k), (1 : ℝ)
            ≤ ∑ _y : Unit, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => zero_le_one
          _ = 1 := by simp
          _ ≤ max 1 θ.Cpiv := le_max_left _ _
      hsupp := fun _ _ _ => nvs_g3Sh hD0 }
  have hShPos : 0 < uSh.ratio := by
    apply div_pos _ hZ_nvs
    have hP35 : uSh.P 3 5 = (d : ℝ)⁻¹ := by
      unfold ShPair.P; simp [uSh]
    have hrow3 : (d : ℝ)⁻¹ ≤ ∑ j ∈ range (nvsX.N + 1), uSh.P 3 j := by
      rw [← hP35]
      exact Finset.single_le_sum (fun j _ => uSh.P_nonneg 3 j) (mem_range.2 (by decide))
    have hsq3 : ((d : ℝ)⁻¹) ^ 2 ≤
        ∑ i ∈ range (nvsX.N + 1), (∑ j ∈ range (nvsX.N + 1), uSh.P i j) ^ 2 := by
      calc ((d : ℝ)⁻¹) ^ 2 ≤ (∑ j ∈ range (nvsX.N + 1), uSh.P 3 j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hrow3 2
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => (∑ j ∈ range (nvsX.N + 1), uSh.P i j) ^ 2)
            (fun i _ => sq_nonneg _) (mem_range.2 (show 3 < nvsX.N + 1 by decide))
    have hpos : 0 < ((d : ℝ)⁻¹) ^ 2 := by positivity
    unfold ShPair.sqSum
    have h2 : 0 ≤ ∑ j ∈ range (nvsX.N + 1), (∑ i ∈ range (nvsX.N + 1), uSh.P i j) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- 3. LoopCycle witness (`g7F d Cm θ 1 1 0 > 0`).
  let uLoop : LoopCycle d Cm θ 1 :=
    { V := Fin 11, X := nvsX, hdeg := hdeg_nvs, hbb := hbb_nvs,
      ι := Unit, Λ := Unit,
      D := { π := id, μ := fun _ _ => ((d : ℝ)⁻¹), A := fun _ _ _ => 1 },
      hD := ⟨fun _ _ => by positivity, fun _ _ _ => zero_le_one⟩,
      ℓ₀ := (), R := (), hR := rfl,
      pivR := fun _ => ⟨3, by decide⟩,
      armR := fun _ => [nvv 3, 10],
      harmR := fun _ => nvs_arm3,
      hcapR := fun _ => jcap_one_mem nvsX hCm (by decide),
      hextR := hext_unit_len1 hd hCext [nvv 3, 10] rfl,
      hsupR := fun _ => hCsup,
      hsh := fun _ _ => ⟨5, by decide, nvs_g3Sh hD0⟩ }
  have hLoopPos : 0 < uLoop.ratio := by
    apply div_pos _ hZ_nvs
    unfold g7Sum
    let i3s : Fin (nvsX.N + 1) := ⟨3, by decide⟩
    have hterm : ((d : ℝ)⁻¹) ^ 2 ≤
        ∑ i : Fin (nvsX.N + 1),
          (∑ ℓ ∈ univ.filter (fun ℓ => uLoop.pivR ℓ = i),
            uLoop.D.μ uLoop.R ℓ * (uLoop.D.pin uLoop.R ℓ).massOn uLoop.ℓ₀ {uLoop.R}) ^ 2 := by
      have heq : (∑ ℓ ∈ univ.filter (fun ℓ => uLoop.pivR ℓ = i3s),
            uLoop.D.μ uLoop.R ℓ * (uLoop.D.pin uLoop.R ℓ).massOn uLoop.ℓ₀ {uLoop.R}) ^ 2 =
          ((d : ℝ)⁻¹) ^ 2 := by
        simp_rw [SCGen.pin_massOn_loop uLoop.D uLoop.ℓ₀ uLoop.hR]
        simp [uLoop, i3s]
      rw [← heq]
      exact Finset.single_le_sum
        (f := fun i : Fin (nvsX.N + 1) =>
          (∑ ℓ ∈ univ.filter (fun ℓ => uLoop.pivR ℓ = i),
            uLoop.D.μ uLoop.R ℓ * (uLoop.D.pin uLoop.R ℓ).massOn uLoop.ℓ₀ {uLoop.R}) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i3s)
    have hpos : 0 < ((d : ℝ)⁻¹) ^ 2 := by positivity
    linarith
  -- 4. LongCycle witness (`g7F d Cm θ 2 1 1 > 0`, 2-cycle `m = 0, A = 1, B = 1`).
  have hγ_le : SCGeom.gammaG1 Cm ≤ 1 := (SCGeom.gammaG1_pos_le hCm).2
  have hinv_dneg : (d : ℝ)⁻¹ ≤ SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (1 : ℕ)) := by
    have h1 : (d : ℝ)⁻¹ = SCGeom.dneg (Real.log d) (1 : ℕ) := by
      rw [SCGeom.dneg_log_nat (by omega : 0 < d), pow_one]
    rw [h1]
    exact SCGeom.dneg_anti hlog (by simpa using hγ_le)
  let uLong : LongCycle d Cm θ 0 1 1 :=
    { V := Fin 11, X := nvX, hdeg := hdeg_nv, hbb := hbb_nv,
      ι := Fin 2, Λ := Unit,
      D := { π := finRotate 2, μ := fun _ _ => ((d : ℝ)⁻¹), A := fun _ _ _ => 1 },
      hD := ⟨fun _ _ => by positivity, fun _ _ _ => zero_le_one⟩,
      ℓ₀ := (), c := Function.Embedding.refl (Fin 2), hc := fun _ => rfl,
      pivR := fun _ => ⟨3, by decide⟩,
      lenV := fun _ => 1, rV := fun _ => 1, sV := fun _ => 1,
      hlen0 := rfl,
      hB := by decide,
      hrs := fun _ _ => by norm_num,
      hsup := fun _ _ _ => hCsup,
      hb := fun _ _ _ => by
        simp only [Fintype.sum_unique, one_mul]
        exact hinv_dneg.trans (le_mul_of_one_le_left (SCGeom.dneg_pos _ _).le hCb),
      ha := fun _ _ _ => by
        simp only [Fintype.sum_unique, mul_one]
        exact hinv_dneg.trans (le_mul_of_one_le_left (SCGeom.dneg_pos _ _).le hCf),
      hret := Or.inl ⟨1, 1, fun _ => [nvv 3, 10], fun _ => [nvv 6, 10], fun _ => 6,
        by norm_num, le_rfl, le_rfl, fun _ => nv_arm3,
        fun _ => jcap_one_mem nvX hCm (show 3 ≤ nvX.N by decide),
        hext_unit_len1 hd hCext [nvv 3, 10] rfl,
        fun _ => nv_arm6,
        fun _ => jcap_one_mem nvX hCm (show 6 ≤ nvX.N by decide),
        hext_unit_len1 hd hCext [nvv 6, 10] rfl,
        fun _ _ _ => nv_relUn hD0⟩ }
  have hLongPos : 0 < uLong.ratio := by
    apply div_pos _ hZ_nv
    unfold g7Sum
    let i3 : Fin (nvX.N + 1) := ⟨3, by decide⟩
    have hpin : (uLong.D.pin (uLong.c 0) ()).massOn () (univ.map uLong.c) = (d : ℝ)⁻¹ := by
      rw [pin_massOn_cycle_eq uLong.D () uLong.c uLong.hc ()]
      unfold SCGen.cycMass
      rw [Fintype.sum_unique, Fin.prod_univ_two]
      simp [uLong, Pi.single_eq_same]
    have hterm : ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 ≤
        ∑ i : Fin (nvX.N + 1),
          (∑ ℓ ∈ univ.filter (fun ℓ => uLong.pivR ℓ = i),
            uLong.D.μ (uLong.c 0) ℓ * (uLong.D.pin (uLong.c 0) ℓ).massOn () (univ.map uLong.c)) ^ 2 := by
      have heq : (∑ ℓ ∈ univ.filter (fun ℓ => uLong.pivR ℓ = i3),
            uLong.D.μ (uLong.c 0) ℓ * (uLong.D.pin (uLong.c 0) ℓ).massOn () (univ.map uLong.c)) ^ 2 =
          ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 := by
        have hfilt : univ.filter (fun ℓ : uLong.Λ => uLong.pivR ℓ = i3) = {()} := by
          ext ℓ; cases ℓ; simp [uLong, i3]
        rw [hfilt, Finset.sum_singleton, hpin]
      rw [← heq]
      exact Finset.single_le_sum
        (f := fun i : Fin (nvX.N + 1) =>
          (∑ ℓ ∈ univ.filter (fun ℓ => uLong.pivR ℓ = i),
            uLong.D.μ (uLong.c 0) ℓ * (uLong.D.pin (uLong.c 0) ℓ).massOn () (univ.map uLong.c)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i3)
    have hpos : 0 < ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) ^ 2 := by positivity
    linarith
  exact ⟨lt_of_lt_of_le hUnPos (le_csSup hBddQ11 (Or.inl ⟨uUn, rfl⟩)),
    lt_of_lt_of_le hShPos (le_csSup hBddQ10 (Or.inr ⟨rfl, uSh, rfl⟩)),
    lt_of_lt_of_le hLoopPos (le_csSup hBddF1 (Or.inl ⟨rfl, rfl, uLoop, rfl⟩)),
    lt_of_lt_of_le hLongPos (le_csSup hBddF2 (Or.inr ⟨0, rfl, uLong, rfl⟩))⟩

end CritFPTAS.GeomG37.N
