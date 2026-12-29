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

private lemma nv_degree {d : ℕ} (hd : 2 ≤ d) (u : Fin 11) : nvX.G.degree u ≤ d + 1 :=
  (nvG_deg_le3 u).trans (by omega)

private lemma nvs_degree {d : ℕ} (hd : 2 ≤ d) (u : Fin 11) : nvsX.G.degree u ≤ d + 1 :=
  (nvsG_deg_le3 u).trans (by omega)

private lemma nv_backbone : SCLevels.IsBackbone nvX.G nvX.v nvX.N :=
  ⟨nvX_ffacts.path_adj, nvX_ffacts.path_inj⟩

private lemma nvs_backbone : SCLevels.IsBackbone nvsX.G nvsX.v nvsX.N :=
  ⟨nvsX_ffacts.path_adj, nvsX_ffacts.path_inj⟩

/-- A single positive entry makes the sum of the squared row and column totals positive. -/
private lemma pair_sq_pos (P : ℕ → ℕ → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : 0 < P i j) :
    0 < ∑ a ∈ range (N + 1), (∑ b ∈ range (N + 1), P a b) ^ 2 +
      ∑ b ∈ range (N + 1), (∑ a ∈ range (N + 1), P a b) ^ 2 := by
  have hr : 0 < ∑ b ∈ range (N + 1), P i b :=
    sum_pos' (fun b _ => hP i b) ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), hij⟩
  refine add_pos_of_pos_of_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), pow_pos hr 2⟩

private lemma un_pos {d Cm : ℕ} {θ : Param} (hd : 2 ≤ d)
    (hb : BddAbove (g3RatioSet d Cm θ 1 1))
    (u : UnPair d Cm θ 1 1) (x : u.Λ₁) (y : u.Λ₂)
    (hm : ∀ a b, 0 < u.μ₁ a * u.μ₂ b * u.Aker a b) :
    0 < g3Q d Cm θ 1 1 := by
  have h : 0 < u.P (u.ipos₁ x) (u.ipos₂ y) := by
    unfold UnPair.P
    refine sum_pos (fun a _ => ?_) ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact sum_pos (fun b _ => hm a b) ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hpos : 0 < u.ratio := div_pos (pair_sq_pos u.P u.P_nonneg (u.ipos₁_le x) (u.ipos₂_le y) h)
    (zG_pos hd u.X u.hdeg)
  exact lt_of_lt_of_le hpos (le_csSup hb (Or.inl ⟨u, rfl⟩))

private lemma sh_pos {d Cm : ℕ} {θ : Param} (hd : 2 ≤ d)
    (hb : BddAbove (g3RatioSet d Cm θ 1 0))
    (u : ShPair d Cm θ 1) (x : u.Λ₁) (y : u.Λ₂) (hy : u.k₂ y ≤ u.X.N)
    (hm : ∀ a b, 0 < u.μ₁ a * u.μ₂ b * u.Aker a b) :
    0 < g3Q d Cm θ 1 0 := by
  have h : 0 < u.P (u.ipos₁ x) (u.k₂ y) := by
    unfold ShPair.P
    refine sum_pos (fun a _ => ?_) ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact sum_pos (fun b _ => hm a b) ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hpos : 0 < u.ratio := div_pos (pair_sq_pos u.P u.P_nonneg (u.ipos₁_le x) hy h)
    (zG_pos hd u.X u.hdeg)
  exact lt_of_lt_of_le hpos (le_csSup hb (Or.inr ⟨rfl, u, rfl⟩))

/-- With a unique label, the constant labeling contributes a positive product
to the pinned mass. Its pivot therefore contributes a positive square. -/
private lemma singleton_g7_pos {ι Λ I : Type} [Fintype ι] [DecidableEq ι]
    [Fintype Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
    (D : SCGen.Diagram ι Λ) (ℓ₀ : Λ) (C : Finset ι) (R : ι) (pivR : Λ → I)
    (hone : ∀ ℓ, ℓ = ℓ₀) (hμ : ∀ v ℓ, 0 < D.μ v ℓ)
    (hA : ∀ v ℓ ℓ', 0 < D.A v ℓ ℓ') :
    0 < g7Sum D ℓ₀ C R pivR := by
  have hm : 0 < (D.pin R ℓ₀).massOn ℓ₀ C := by
    unfold SCGen.Diagram.massOn
    refine sum_pos (fun ℓ _ => ?_)
      ⟨fun _ => ℓ₀, SCGen.mem_labelsOn.mpr (fun _ _ => rfl)⟩
    refine prod_pos (fun v _ => mul_pos ?_ (hA v (ℓ v) (ℓ (D.π v))))
    change 0 < Function.update D.μ R (Pi.single ℓ₀ 1) v (ℓ v)
    by_cases hv : v = R
    · subst v
      rw [Function.update_self, hone (ℓ R), Pi.single_eq_same]
      exact zero_lt_one
    · rw [Function.update_of_ne hv]
      exact hμ _ _
  unfold g7Sum
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨pivR ℓ₀, mem_univ _, pow_pos ?_ 2⟩
  refine sum_pos (fun ℓ _ => ?_) ⟨ℓ₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  rw [hone ℓ]
  exact mul_pos (hμ R ℓ₀) hm

private lemma loop_pos {d Cm : ℕ} {θ : Param} (hd : 2 ≤ d)
    (hb : BddAbove (g7RatioSet d Cm θ 1 1 0))
    (u : LoopCycle d Cm θ 1) (hone : ∀ ℓ, ℓ = u.ℓ₀)
    (hμ : ∀ v ℓ, 0 < u.D.μ v ℓ) (hA : ∀ v ℓ ℓ', 0 < u.D.A v ℓ ℓ') :
    0 < g7F d Cm θ 1 1 0 := by
  have hpos : 0 < u.ratio := div_pos (singleton_g7_pos u.D u.ℓ₀ {u.R} u.R u.pivR hone hμ hA)
    (zG_pos hd u.X u.hdeg)
  exact lt_of_lt_of_le hpos (le_csSup hb (Or.inl ⟨rfl, rfl, u, rfl⟩))

private lemma long_pos {d Cm : ℕ} {θ : Param} (hd : 2 ≤ d)
    (hb : BddAbove (g7RatioSet d Cm θ 2 1 1))
    (u : LongCycle d Cm θ 0 1 1) (hone : ∀ ℓ, ℓ = u.ℓ₀)
    (hμ : ∀ v ℓ, 0 < u.D.μ v ℓ) (hA : ∀ v ℓ ℓ', 0 < u.D.A v ℓ ℓ') :
    0 < g7F d Cm θ 2 1 1 := by
  have hpos : 0 < u.ratio := div_pos (singleton_g7_pos u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR hone hμ hA)
    (zG_pos hd u.X u.hdeg)
  exact lt_of_lt_of_le hpos (le_csSup hb (Or.inr ⟨0, rfl, u, rfl⟩))

set_option maxHeartbeats 450000 in
private lemma un_witness {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hb : BddAbove (g3RatioSet d Cm θ 1 1)) : 0 < g3Q d Cm θ 1 1 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  -- 1. UnPair witness (`g3Q d Cm θ 1 1 > 0`).
  let uUn : UnPair d Cm θ 1 1 :=
    { V := Fin 11, X := nvX, hdeg := nv_degree hd, hbb := nv_backbone, Λ₁ := Unit, Λ₂ := Unit,
      ipos₁ := fun _ => 3, arm₁ := fun _ => [nvv 3, 10], μ₁ := fun _ => ((d : ℝ)⁻¹),
      ipos₂ := fun _ => 6, arm₂ := fun _ => [nvv 6, 10], μ₂ := fun _ => ((d : ℝ)⁻¹),
      Aker := fun _ _ => 1, hμ₁ := fun _ => hinv.le, hμ₂ := fun _ => hinv.le,
      hAker0 := fun _ _ => zero_le_one, hAkerSup := fun _ _ => hCsup,
      harm₁ := fun _ => nv_arm3, harm₂ := fun _ => nv_arm6,
      hcap₁ := fun _ => jcap_one_mem nvX hCm (by decide),
      hcap₂ := fun _ => jcap_one_mem nvX hCm (by decide),
      hext₁ := hext_unit_len1 hd hCext [nvv 3, 10] rfl,
      hext₂ := hext_unit_len1 hd hCext [nvv 6, 10] rfl,
      hsupp := fun _ _ _ => nv_relUn hD0 }
  exact un_pos hd hb uUn () ()
    (fun _ _ => mul_pos (mul_pos hinv hinv) zero_lt_one)

set_option maxHeartbeats 450000 in
private lemma sh_witness {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hb : BddAbove (g3RatioSet d Cm θ 1 0)) : 0 < g3Q d Cm θ 1 0 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  -- 2. ShPair witness (`g3Q d Cm θ 1 0 > 0`).
  let uSh : ShPair d Cm θ 1 :=
    { V := Fin 11, X := nvsX, hdeg := nvs_degree hd, hbb := nvs_backbone, Λ₁ := Unit, Λ₂ := Unit,
      ipos₁ := fun _ => 3, arm₁ := fun _ => [nvv 3, 10], μ₁ := fun _ => ((d : ℝ)⁻¹),
      k₂ := fun _ => 5, μ₂ := fun _ => 1, Aker := fun _ _ => 1,
      hμ₁ := fun _ => hinv.le, hμ₂ := fun _ => zero_le_one,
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
  exact sh_pos hd hb uSh () () (show 5 ≤ nvsX.N by decide)
    (fun _ _ => mul_pos (mul_pos hinv zero_lt_one) zero_lt_one)

set_option maxHeartbeats 450000 in
private lemma loop_witness {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hb : BddAbove (g7RatioSet d Cm θ 1 1 0)) : 0 < g7F d Cm θ 1 1 0 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  -- 3. LoopCycle witness (`g7F d Cm θ 1 1 0 > 0`).
  let uLoop : LoopCycle d Cm θ 1 :=
    { V := Fin 11, X := nvsX, hdeg := nvs_degree hd, hbb := nvs_backbone,
      ι := Unit, Λ := Unit,
      D := { π := id, μ := fun _ _ => ((d : ℝ)⁻¹), A := fun _ _ _ => 1 },
      hD := ⟨fun _ _ => hinv.le, fun _ _ _ => zero_le_one⟩,
      ℓ₀ := (), R := (), hR := rfl,
      pivR := fun _ => ⟨3, by decide⟩,
      armR := fun _ => [nvv 3, 10],
      harmR := fun _ => nvs_arm3,
      hcapR := fun _ => jcap_one_mem nvsX hCm (by decide),
      hextR := hext_unit_len1 hd hCext [nvv 3, 10] rfl,
      hsupR := fun _ => hCsup,
      hsh := fun _ _ => ⟨5, by decide, nvs_g3Sh hD0⟩ }
  exact loop_pos hd hb uLoop (fun ℓ => (show (ℓ : Unit) = () from Subsingleton.elim _ _)) (fun _ _ => hinv)
    (fun _ _ _ => zero_lt_one)

set_option maxHeartbeats 450000 in
private lemma long_witness {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (θ : Param) (hD0 : 1 ≤ θ.D0) (hCsup : 1 ≤ θ.Csup) (hCext : 1 ≤ θ.Cext)
    (hCf : 1 ≤ θ.Cf) (hCb : 1 ≤ θ.Cb)
    (hb : BddAbove (g7RatioSet d Cm θ 2 1 1)) : 0 < g7F d Cm θ 2 1 1 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
  -- 4. LongCycle witness (`g7F d Cm θ 2 1 1 > 0`, 2-cycle `m = 0, A = 1, B = 1`).
  have hγ_le : SCGeom.gammaG1 Cm ≤ 1 := (SCGeom.gammaG1_pos_le hCm).2
  have hinv_dneg : (d : ℝ)⁻¹ ≤ SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (1 : ℕ)) := by
    have h1 : (d : ℝ)⁻¹ = SCGeom.dneg (Real.log d) (1 : ℕ) := by
      rw [SCGeom.dneg_log_nat (by omega : 0 < d), pow_one]
    rw [h1]
    exact SCGeom.dneg_anti hlog (by simpa using hγ_le)
  let uLong : LongCycle d Cm θ 0 1 1 :=
    { V := Fin 11, X := nvX, hdeg := nv_degree hd, hbb := nv_backbone,
      ι := Fin 2, Λ := Unit,
      D := { π := finRotate 2, μ := fun _ _ => ((d : ℝ)⁻¹), A := fun _ _ _ => 1 },
      hD := ⟨fun _ _ => hinv.le, fun _ _ _ => zero_le_one⟩,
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
  exact long_pos hd hb uLong (fun ℓ => (show (ℓ : Unit) = () from Subsingleton.elim _ _)) (fun _ _ => hinv)
    (fun _ _ _ => zero_lt_one)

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
  exact ⟨un_witness hd hCm θ hD0 hCsup hCext hBddQ11,
    sh_witness hd hCm θ hD0 hCsup hCext hBddQ10,
    loop_witness hd hCm θ hD0 hCsup hCext hBddF1,
    long_witness hd hCm θ hD0 hCsup hCext hCf hCb hBddF2⟩

end CritFPTAS.GeomG37.N
