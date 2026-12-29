import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCLargeBasic

/-!
# CUTS-UL node `p3_bad_roots` (proved node, assumes `CutCondESepStmt`)

Proves `P3BadRootsStmt d` (`proof/cuts.md:62,84`): deterministic bound for zero-activity,
multiply-attached, crowded, and unretained `(P3)` exterior roots by `C (Θ_dy + ‖W_ext‖₁)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bounded average property `|condE μ B f σ| ≤ M` when `|f| ≤ M` and `μ ≥ 0` (`cuts.md:84`). -/
private lemma condE_abs_le {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    {f : (V → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ τ, |f τ| ≤ M) (σ : V → Bool) :
    |SCCutsPre.condE μ B f σ| ≤ M := by
  unfold SCCutsPre.condE
  set den := ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) with hden
  have hden0 : 0 ≤ den := Finset.sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hnum : |∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0)| ≤ M * den := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hden, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hμ τ), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf τ) (hμ τ)
    · simp
  rcases hden0.lt_or_eq with hpos | hzero
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hnum
  · rw [← hzero, div_zero, abs_zero]; exact hM

/-- Squared centered conditional occupancy is at most `1` (`cuts.md:62`). -/
private lemma condE_occB_sub_Ex_sq_le_one {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ)
    (hμ1 : ∑ τ, μ τ = 1) (S : Finset V) (x : V) (σ : V → Bool) :
    (SCCutsPre.condE μ S (SCCutsPre.occB x) σ - SCCutsPre.Ex μ (SCCutsPre.occB x)) ^ 2 ≤ 1 := by
  have hocc : ∀ τ, 0 ≤ SCCutsPre.occB x τ ∧ SCCutsPre.occB x τ ≤ 1 := fun τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hcond : 0 ≤ SCCutsPre.condE μ S (SCCutsPre.occB x) σ ∧
      SCCutsPre.condE μ S (SCCutsPre.occB x) σ ≤ 1 := by
    unfold SCCutsPre.condE
    have hnum0 : 0 ≤ ∑ τ, (if (∀ z ∈ S, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) :=
      Finset.sum_nonneg fun τ _ => by
        split_ifs
        · exact mul_nonneg (hμ τ) (hocc τ).1
        · exact le_rfl
    have hden0 : 0 ≤ ∑ τ, (if (∀ z ∈ S, τ z = σ z) then μ τ else 0) :=
      Finset.sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
    have hle : ∑ τ, (if (∀ z ∈ S, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) ≤
        ∑ τ, (if (∀ z ∈ S, τ z = σ z) then μ τ else 0) :=
      Finset.sum_le_sum fun τ _ => by
        split_ifs
        · calc μ τ * SCCutsPre.occB x τ ≤ μ τ * 1 := mul_le_mul_of_nonneg_left (hocc τ).2 (hμ τ)
            _ = μ τ := mul_one _
        · exact le_rfl
    exact ⟨div_nonneg hnum0 hden0, div_le_one_of_le₀ hle hden0⟩
  have hEx0 : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ τ) (hocc τ).1
  have hEx1 : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 := by
    calc SCCutsPre.Ex μ (SCCutsPre.occB x) = ∑ τ, μ τ * SCCutsPre.occB x τ := rfl
      _ ≤ ∑ τ, μ τ * 1 := Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hocc τ).2 (hμ τ)
      _ = 1 := by simp [hμ1]
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [hcond.1, hcond.2]

/-- A site with activity `0` contributes `0` to `hcMu * occB` (`cuts.md:62`). -/
private lemma hcMu_mul_occB_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ}
    {x : V} (hx : lam x = 0) (τ : V → Bool) :
    SCProb.hcMu G lam τ * SCCutsPre.occB x τ = 0 := by
  by_cases hτ : τ x = true
  · have hmem : x ∈ SCProb.occSet τ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩
    have hw : SCProb.hcWeight G lam τ = 0 := by
      unfold SCProb.hcWeight
      split_ifs
      · exact Finset.prod_eq_zero hmem hx
      · rfl
    simp [SCProb.hcMu, hw]
  · have hocc : SCCutsPre.occB x τ = 0 := by
      unfold SCCutsPre.occB
      simp [hτ]
    rw [hocc, mul_zero]

/-- Tower identity on an `S`-fiber for `S ⊆ B₂` (`cuts.md:62,156`). -/
private lemma sum_fiber_mul_condE {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ)
    {S B₂ : Finset V} (hSB : S ⊆ B₂) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    ∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ z ∈ S, τ z = σ z),
        μ τ * SCCutsPre.condE μ B₂ f τ =
      ∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ z ∈ S, τ z = σ z), μ τ * f τ := by
  set FS := univ.filter (fun τ : V → Bool => ∀ z ∈ S, τ z = σ z) with hFS
  let res : (V → Bool) → (B₂ → Bool) := fun τ z => τ z.1
  rw [← Finset.sum_fiberwise_of_maps_to (s := FS) (t := (univ : Finset (B₂ → Bool)))
    (g := res) (fun _ _ => Finset.mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := FS) (t := (univ : Finset (B₂ → Bool)))
    (g := res) (fun _ _ => Finset.mem_univ _)]
  symm
  refine Finset.sum_congr rfl fun α _ => ?_
  set Fα := FS.filter (fun τ => res τ = α) with hFα
  rcases Fα.eq_empty_or_nonempty with hempty | ⟨τ₀, hτ₀⟩
  · simp [hempty]
  · have hτ₀FS : τ₀ ∈ FS := (Finset.mem_filter.1 hτ₀).1
    have hτ₀res : res τ₀ = α := (Finset.mem_filter.1 hτ₀).2
    have hτ₀S : ∀ z ∈ S, τ₀ z = σ z := (Finset.mem_filter.1 hτ₀FS).2
    have hmem_iff : ∀ τ ∈ Fα, ∀ τ' : V → Bool, (∀ z ∈ B₂, τ' z = τ z) ↔ τ' ∈ Fα := by
      intro τ hτ τ'
      have hτres : res τ = α := (Finset.mem_filter.1 hτ).2
      constructor
      · intro heq
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => ?_⟩, ?_⟩
        · have hzB : z ∈ B₂ := hSB hz
          have h1 : τ' z = τ z := heq z hzB
          have h2 : τ z = τ₀ z := by
            have := congrFun (hτres.trans hτ₀res.symm) ⟨z, hzB⟩
            simpa [res] using this
          rw [h1, h2, hτ₀S z hz]
        · funext z
          have h1 : τ' z.1 = τ z.1 := heq z.1 z.2
          have h2 : τ z.1 = α z := congrFun hτres z
          exact h1.trans h2
      · intro hτ' z hz
        have hτ'res : res τ' = α := (Finset.mem_filter.1 hτ').2
        have := congrFun (hτ'res.trans hτres.symm) ⟨z, hz⟩
        simpa [res] using this
    have hcond_eq : ∀ τ ∈ Fα, SCCutsPre.condE μ B₂ f τ =
        (∑ τ' ∈ Fα, μ τ' * f τ') / ∑ τ' ∈ Fα, μ τ' := by
      intro τ hτ
      unfold SCCutsPre.condE
      have hnum : (∑ τ', if (∀ z ∈ B₂, τ' z = τ z) then μ τ' * f τ' else 0) =
          ∑ τ' ∈ Fα, μ τ' * f τ' := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext τ'
        simp [hmem_iff τ hτ τ']
      have hden : (∑ τ', if (∀ z ∈ B₂, τ' z = τ z) then μ τ' else 0) =
          ∑ τ' ∈ Fα, μ τ' := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext τ'
        simp [hmem_iff τ hτ τ']
      rw [hnum, hden]
    rw [Finset.sum_congr rfl fun τ hτ => by rw [hcond_eq τ hτ]]
    rw [← Finset.sum_mul]
    by_cases h0 : ∑ τ' ∈ Fα, μ τ' = 0
    · rw [h0, zero_mul]
      have hz : ∀ τ' ∈ Fα, μ τ' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ => hμ τ').1 h0
      exact (Finset.sum_eq_zero fun τ' hτ' => by rw [hz τ' hτ', zero_mul]).symm
    · exact mul_div_cancel₀ _ h0

/-- Separation plus tower property expresses `Ex - condE S` as `condE S` of `Mcut` (`cuts.md:62,156`). -/
private lemma ex_sub_condE_eq_condE_mcut {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ)
    (B S : Finset V) (x : V) {σ : V → Bool} (hσ : 0 < μ σ)
    (hsep_x : ∀ τ : V → Bool, 0 < μ τ →
      SCCutsPre.condE μ (B ∪ S) (SCCutsPre.occB x) τ = SCCutsPre.condE μ B (SCCutsPre.occB x) τ) :
    SCCutsPre.Ex μ (SCCutsPre.occB x) - SCCutsPre.condE μ S (SCCutsPre.occB x) σ =
      SCCutsPre.condE μ S
        (fun τ => SCCutsPre.condE μ B
          (fun τ' => SCCutsPre.Ex μ (SCCutsPre.occB x) - SCCutsPre.occB x τ') τ) σ := by
  set px := SCCutsPre.Ex μ (SCCutsPre.occB x) with hpx
  set FS := univ.filter (fun τ : V → Bool => ∀ z ∈ S, τ z = σ z) with hFS
  set DS := ∑ τ ∈ FS, μ τ with hDS
  have hσFS : σ ∈ FS := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  have hDS_pos : 0 < DS := lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hμ τ) hσFS)
  have hpt : ∀ τ : V → Bool,
      μ τ * SCCutsPre.condE μ B (fun τ' => px - SCCutsPre.occB x τ') τ =
        μ τ * (px - SCCutsPre.condE μ (B ∪ S) (SCCutsPre.occB x) τ) := by
    intro τ
    rcases (hμ τ).lt_or_eq with hτ | hτ0
    · set FB := univ.filter (fun τ' : V → Bool => ∀ z ∈ B, τ' z = τ z) with hFB
      set DB := ∑ τ' ∈ FB, μ τ' with hDB
      have hτFB : τ ∈ FB := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      have hDB_pos : 0 < DB := lt_of_lt_of_le hτ (Finset.single_le_sum (fun τ' _ => hμ τ') hτFB)
      have hB_eq : SCCutsPre.condE μ B (fun τ' => px - SCCutsPre.occB x τ') τ =
          px - SCCutsPre.condE μ B (SCCutsPre.occB x) τ := by
        unfold SCCutsPre.condE
        simp only [← Finset.sum_filter, ← hFB, ← hDB]
        have hnum : ∑ τ' ∈ FB, μ τ' * (px - SCCutsPre.occB x τ') =
            DB * px - ∑ τ' ∈ FB, μ τ' * SCCutsPre.occB x τ' := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hDB]
        rw [hnum, sub_div, mul_div_cancel_left₀ _ hDB_pos.ne']
      rw [hB_eq, hsep_x τ hτ]
    · rw [← hτ0, zero_mul, zero_mul]
  have hsum_eq : ∑ τ ∈ FS, μ τ * SCCutsPre.condE μ B (fun τ' => px - SCCutsPre.occB x τ') τ =
      DS * px - ∑ τ ∈ FS, μ τ * SCCutsPre.occB x τ := by
    calc ∑ τ ∈ FS, μ τ * SCCutsPre.condE μ B (fun τ' => px - SCCutsPre.occB x τ') τ
        = ∑ τ ∈ FS, μ τ * (px - SCCutsPre.condE μ (B ∪ S) (SCCutsPre.occB x) τ) :=
            Finset.sum_congr rfl fun τ _ => hpt τ
      _ = DS * px - ∑ τ ∈ FS, μ τ * SCCutsPre.condE μ (B ∪ S) (SCCutsPre.occB x) τ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hDS]
      _ = DS * px - ∑ τ ∈ FS, μ τ * SCCutsPre.occB x τ := by
            rw [sum_fiber_mul_condE hμ Finset.subset_union_right (SCCutsPre.occB x) σ]
  symm
  change (∑ τ, if (∀ z ∈ S, τ z = σ z) then
        μ τ * SCCutsPre.condE μ B (fun τ' => px - SCCutsPre.occB x τ') τ else 0) /
      (∑ τ, if (∀ z ∈ S, τ z = σ z) then μ τ else 0) =
    px - (∑ τ, if (∀ z ∈ S, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) /
      (∑ τ, if (∀ z ∈ S, τ z = σ z) then μ τ else 0)
  simp only [← Finset.sum_filter, ← hFS, ← hDS]
  rw [hsum_eq, sub_div, mul_div_cancel_left₀ _ hDS_pos.ne']

/-- If `x ∈ S`, the zero-length path `[x]` witnesses `1 ≤ hitMass d H S x` (`cuts.md:55,62`). -/
private lemma one_le_hitMass_of_mem (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) {x : V} (hxS : x ∈ S) :
    1 ≤ SCCutsPre.hitMass d H S x := by
  unfold SCCutsPre.hitMass
  have hmem : [x] ∈ (Walks.pfrom H x).filter
      (fun γ => γ.getLastD x ∈ S ∧ ∀ v ∈ γ.dropLast, v ∉ S) :=
    Finset.mem_filter.2
      ⟨Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩, by simp [hxS]⟩
  have hle := Finset.single_le_sum (f := fun γ : List V => ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)))
    (fun _ _ => by positivity) hmem
  simpa using hle

/-- Every exterior root in `exRoots G Pth` has at least one incident pivot in `Pth` (`cuts.md:24`). -/
private lemma pivots_card_pos_of_mem_exRoots (G : SimpleGraph V) [DecidableRel G.Adj]
    (Pth : List V) {x : V} (hx : x ∈ SCCutsPre.exRoots G Pth) :
    0 < (SCCutsPre.pivots G Pth x).card := by
  rw [SCCutsPre.exRoots, Finset.mem_sdiff] at hx
  obtain ⟨hxA, hxP⟩ := hx
  rw [SCTransport.setA, Finset.mem_union] at hxA
  rcases hxA with hxP' | hbi
  · exact absurd hxP' hxP
  · rw [Finset.mem_biUnion] at hbi
    obtain ⟨u, huP, hux⟩ := hbi
    rw [SimpleGraph.mem_neighborFinset] at hux
    exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨huP, hux.symm⟩⟩

end helpers

/-- Deterministic bound for zero, multiply-attached, crowded, and unretained `(P3)` roots (`proof/cuts.md:62,84`). -/
theorem p3_bad_roots_proof {d : ℕ} (hd : 2 ≤ d) (hsep : CutCondESepStmt d) : P3BadRootsStmt d := by
  intro lamLo L hlo
  obtain ⟨C_ext, H_cext⟩ := SCCutsPre.cut_ext hd L
  obtain ⟨Cp, hCp, H_p8e⟩ := SCCutsPre.p8_ext hd lamLo hlo L 4 C_ext
  refine ⟨max (2 * Cp ^ 2) 64, by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth hPsimp hPne par hpar Kt hKt lam hLamExt σ hσ
  classical
  set H := Walks.exG G Pth.toFinset with hHdef
  set X := SCCutsPre.exRoots G Pth with hXdef
  set S := SCCutsPre.crowdSet H X par L with hSdef
  set W := SCCutsPre.Wext G d Pth par L with hWdef
  set A := SCTransport.setA G Pth with hAdef
  set μ := SCProb.hcMu G lam with hμdef
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    by_cases hP : v ∈ Pth.toFinset
    · rw [hLamExt.1 v hP]
    · by_cases hX : v ∈ X
      · rcases hLamExt.2.1 v hX with h0 | ⟨h1, _⟩
        · rw [h0]
        · linarith
      · rw [hLamExt.2.2 v hP hX]; exact (lamc_pos hd).le
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G lam hlam0
  have hW_nn : ∀ z, 0 ≤ W z := fun z => by
    unfold W SCCutsPre.Wext
    split_ifs
    · exact add_nonneg
        (tsum_nonneg fun J => mul_nonneg (by positivity)
          (SCCutsPre.N.p6_ext_aux.bExt_nonneg (by omega : 1 ≤ d) hdeg Pth z (J + 1)))
        (SCCutsPre.N.p6_ext_aux.hitMass_nonneg d _ _ z)
    · exact le_rfl
  let term : V → ℝ := fun x =>
    (SCCutsPre.condE μ S (SCCutsPre.occB x) σ - SCCutsPre.Ex μ (SCCutsPre.occB x)) ^ 2
  set X_bad := X.filter (fun x =>
      ¬ (0 < lam x ∧ (SCCutsPre.pivots G Pth x).card = 1 ∧ x ∉ S ∧
         SCCutsPre.Retained G d Kt A (SCCutsPre.dyScale (SCCutsPre.rx G d W x)) x)) with hXbad
  let goodGeom : V → Prop := fun x =>
    0 < lam x ∧ (SCCutsPre.pivots G Pth x).card = 1 ∧ x ∉ S
  set X_unret := X_bad.filter goodGeom with hXunret
  set X_other := X_bad.filter (fun x => ¬ goodGeom x) with hXother
  have hsplit : ∑ x ∈ X_bad, term x =
      (∑ x ∈ X_unret, term x) + (∑ x ∈ X_other, term x) :=
    (Finset.sum_filter_add_sum_filter_not X_bad goodGeom term).symm
  -- Part 1: zero-activity, multiply-attached, and crowded roots are bounded by `64 * ∑ z, W z`
  have hother_le : ∑ x ∈ X_other, term x ≤ 64 * ∑ z, W z := by
    have hpt : ∀ x ∈ X_other, term x ≤ 64 * W x := by
      intro x hx
      have ⟨hx_bad, hng⟩ := Finset.mem_filter.1 hx
      have hxX : x ∈ X := (Finset.mem_filter.1 hx_bad).1
      by_cases hlamx : 0 < lam x
      · have hterm1 : term x ≤ 1 := condE_occB_sub_Ex_sq_le_one hμ0 hμ1 S x σ
        by_cases hpiv1 : (SCCutsPre.pivots G Pth x).card = 1
        · -- Then `x ∈ S`, so `1 ≤ hitMass ≤ W x`
          have hxS : x ∈ S := by
            by_contra hxnotS
            exact hng ⟨hlamx, hpiv1, hxnotS⟩
          have hhit1 : 1 ≤ SCCutsPre.hitMass d H S x := one_le_hitMass_of_mem d H S hxS
          have htsum_nn : 0 ≤ ∑' J : ℕ,
              ((2 + (J : ℝ)) ^ 6)⁻¹ * SCCutsPre.bExt G d Pth x (J + 1) :=
            tsum_nonneg fun J => mul_nonneg (by positivity)
              (SCCutsPre.N.p6_ext_aux.bExt_nonneg (by omega : 1 ≤ d) hdeg Pth x (J + 1))
          have hW1 : 1 ≤ W x := by
            unfold W SCCutsPre.Wext
            rw [if_pos hxX]
            linarith
          linarith
        · -- Multiply-attached: `2 ≤ (pivots x).card`, so `bExt x 1 = 1` and `1/64 ≤ W x`
          have hpiv_pos : 0 < (SCCutsPre.pivots G Pth x).card :=
            pivots_card_pos_of_mem_exRoots G Pth hxX
          have hpiv2 : 2 ≤ (SCCutsPre.pivots G Pth x).card := by omega
          have hb1 : SCCutsPre.bExt G d Pth x 1 = 1 := by
            unfold SCCutsPre.bExt; rw [if_pos hpiv2]
          have ht0 := SCCutsPre.N.p6_ext_aux.term_le_Wext (by omega : 1 ≤ d) hdeg Pth par L hxX 0
          rw [hb1] at ht0
          have hW64 : (1 / 64 : ℝ) ≤ W x := by
            have : ((2 + ((0 : ℕ) : ℝ)) ^ 6)⁻¹ * 1 = (1 / 64 : ℝ) := by norm_num
            linarith
          linarith
      · -- Zero activity: `lam x = 0` gives `term x = 0`
        have hlam0x : lam x = 0 := le_antisymm (not_lt.1 hlamx) (hlam0 x)
        have hmul0 : ∀ τ : V → Bool, μ τ * SCCutsPre.occB x τ = 0 :=
          hcMu_mul_occB_eq_zero G hlam0x
        have hEx0 : SCCutsPre.Ex μ (SCCutsPre.occB x) = 0 := by
          unfold SCCutsPre.Ex
          exact Finset.sum_eq_zero fun τ _ => hmul0 τ
        have hcond0 : SCCutsPre.condE μ S (SCCutsPre.occB x) σ = 0 := by
          unfold SCCutsPre.condE
          have hnum : (∑ τ, if (∀ z ∈ S, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) = 0 :=
            Finset.sum_eq_zero fun τ _ => by simp [hmul0 τ]
          rw [hnum, zero_div]
        have hterm0 : term x = 0 := by
          simp [term, hcond0, hEx0]
        rw [hterm0]
        linarith [hW_nn x]
    calc ∑ x ∈ X_other, term x
        ≤ ∑ x ∈ X_other, 64 * W x := Finset.sum_le_sum hpt
      _ = 64 * ∑ x ∈ X_other, W x := by rw [← Finset.mul_sum]
      _ ≤ 64 * ∑ z, W z :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hW_nn) (by norm_num)
  -- Part 2: unretained singly-attached uncrowded positive roots via `cut_ext`, `hsep`, `p8_ext`
  have hunret_le : ∑ x ∈ X_unret, term x ≤ 2 * Cp ^ 2 * SCTransport.thetaDy G d Kt A := by
    let kOf : V → ℕ := fun x => Nat.log 2 (SCCutsPre.rx G d W x)
    set Ks : Finset ℕ := X_unret.image kOf with hKsdef
    have hfib : ∑ x ∈ X_unret, term x =
        ∑ k ∈ Ks, ∑ x ∈ X_unret.filter (fun x => kOf x = k), term x := by
      rw [Finset.sum_fiberwise_of_maps_to (s := X_unret) (t := Ks) (g := kOf)
        (fun x hx => Finset.mem_image_of_mem kOf hx)]
    rw [hfib]
    have hscale : ∀ k ∈ Ks,
        ∑ x ∈ X_unret.filter (fun x => kOf x = k), term x ≤
          2 * Cp ^ 2 *
            ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
      intro k _
      have hterm_k : ∀ x ∈ X_unret.filter (fun x => kOf x = k),
          term x ≤ 2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        intro x hx
        have ⟨hx_unret, hkx⟩ := Finset.mem_filter.1 hx
        have ⟨hx_bad, hlamx, hpiv1, hxnotS⟩ := Finset.mem_filter.1 hx_unret
        have hxX : x ∈ X := (Finset.mem_filter.1 hx_bad).1
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hpiv1
        have haP : a ∈ Pth.toFinset := by
          have : a ∈ SCCutsPre.pivots G Pth x := by rw [ha_eq]; exact Finset.mem_singleton_self a
          exact (Finset.mem_filter.1 this).1
        have hlam_a : lam a = 0 := hLamExt.1 a haP
        obtain ⟨T, hT_adm, hT_out⟩ :=
          H_cext V G hdeg Pth hPsimp hPne par hpar W hW_nn (fun _ => le_rfl) x a hxX ha_eq hxnotS
        have hS_disj : ∀ γ ∈ T.S, T.lab γ ∉ S := by
          intro γ hγ
          by_cases hnil : γ = []
          · subst hnil; rwa [hT_adm.cut.root_lab]
          · intro hmem
            exact hT_out γ hγ hnil (Finset.mem_union_right _ hmem)
        have hT_int : ∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ Pth.toFinset ∪ X := fun γ hγ hne hmem =>
          hT_out γ hγ hne (Finset.mem_union_left _ hmem)
        have hsep_x : ∀ τ : V → Bool, 0 < μ τ →
            SCCutsPre.condE μ (SCCutsPre.bdry d T ∪ S) (SCCutsPre.occB x) τ =
              SCCutsPre.condE μ (SCCutsPre.bdry d T) (SCCutsPre.occB x) τ :=
          hsep V G lam hlam0 S a x T hT_adm.cut hlam_a hS_disj
        have hmcut_bd : ∀ τ : V → Bool,
            |SCCutsPre.condE μ (SCCutsPre.bdry d T)
                (fun τ' => SCCutsPre.Ex μ (SCCutsPre.occB x) - SCCutsPre.occB x τ') τ| ≤
              Cp / Real.sqrt (1 + (SCCutsPre.rx G d W x : ℝ)) := fun τ =>
          H_p8e V G hdeg Pth hPsimp hPne par hpar W hW_nn (fun _ => le_rfl)
            lam hLamExt x a hxX ha_eq hlamx T hT_adm hT_int τ
        have habs_le : |SCCutsPre.condE μ S (SCCutsPre.occB x) σ -
              SCCutsPre.Ex μ (SCCutsPre.occB x)| ≤
            Cp / Real.sqrt (1 + (SCCutsPre.rx G d W x : ℝ)) := by
          rw [abs_sub_comm, ex_sub_condE_eq_condE_mcut hμ0 (SCCutsPre.bdry d T) S x hσ hsep_x]
          exact condE_abs_le hμ0 S (by positivity) hmcut_bd σ
        set n := SCCutsPre.rx G d W x with hndef
        have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
        have hsq : term x ≤ Cp ^ 2 / (1 + (n : ℝ)) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          rw [sq_abs, div_pow, Real.sq_sqrt h1n.le] at h1
          exact h1
        have h2k_le : (2 : ℝ) ^ k ≤ 1 + (n : ℝ) := by
          have hnat : 2 ^ k ≤ 1 + n := by
            rw [← hkx]
            change 2 ^ Nat.log 2 (SCCutsPre.rx G d W x) ≤ 1 + n
            rw [← hndef]
            by_cases hn0 : n = 0
            · simp [hn0]
            · have := Nat.pow_log_le_self 2 hn0
              omega
          exact_mod_cast hnat
        have hinv_le : (1 + (n : ℝ))⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hle1 : (1 + (n : ℝ))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ h2k_pos h2k_le
          have heq : ((2 : ℝ) ^ k)⁻¹ = 2 * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ, one_div, inv_pow]; ring
          linarith
        calc term x ≤ Cp ^ 2 / (1 + (n : ℝ)) := hsq
          _ = Cp ^ 2 * (1 + (n : ℝ))⁻¹ := div_eq_mul_inv _ _
          _ ≤ Cp ^ 2 * (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
          _ = 2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have hsub : X_unret.filter (fun x => kOf x = k) ⊆
          SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A := by
        intro x hx
        have ⟨hx_unret, hkx⟩ := Finset.mem_filter.1 hx
        have ⟨hx_bad, hlamx, hpiv1, hxnotS⟩ := Finset.mem_filter.1 hx_unret
        have hnotgood := (Finset.mem_filter.1 hx_bad).2
        have hnotRet : ¬ SCCutsPre.Retained G d Kt A
            (SCCutsPre.dyScale (SCCutsPre.rx G d W x)) x :=
          fun hRet => hnotgood ⟨hlamx, hpiv1, hxnotS, hRet⟩
        unfold SCCutsPre.Retained at hnotRet
        rw [not_not] at hnotRet
        have hs_eq : (1 : ℝ) / (SCCutsPre.dyScale (SCCutsPre.rx G d W x) : ℝ) =
            (1 / 2 : ℝ) ^ k := by
          unfold SCCutsPre.dyScale
          rw [show Nat.log 2 (SCCutsPre.rx G d W x) = k from hkx]
          push_cast
          rw [one_div, one_div, inv_pow]
        rwa [hs_eq] at hnotRet
      have hcard_le : ((X_unret.filter (fun x => kOf x = k)).card : ℝ) ≤
          ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      calc ∑ x ∈ X_unret.filter (fun x => kOf x = k), term x
          ≤ ∑ _x ∈ X_unret.filter (fun x => kOf x = k), (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) :=
            Finset.sum_le_sum hterm_k
        _ = ((X_unret.filter (fun x => kOf x = k)).card : ℝ) *
              (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by simp
        _ ≤ ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ) *
              (2 * Cp ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * Cp ^ 2 *
              ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
            ring
    have hsumm : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (A.card : ℝ)) := by
        have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact ((h1.mul_left (1 / 2 : ℝ)).mul_right (A.card : ℝ)).congr fun k => by
          rw [pow_succ]; ring
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ k ∈ Ks, ∑ x ∈ X_unret.filter (fun x => kOf x = k), term x
        ≤ ∑ k ∈ Ks, 2 * Cp ^ 2 *
            ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) :=
          Finset.sum_le_sum hscale
      _ = 2 * Cp ^ 2 * ∑ k ∈ Ks,
            ((1 / 2 : ℝ) ^ (k + 1) * ((SCTransport.Hset G d Kt ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Cp ^ 2 * SCTransport.thetaDy G d Kt A := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsumm.sum_le_tsum Ks (fun k _ => by positivity)
  -- Combine the two parts
  have htheta_nn : 0 ≤ SCTransport.thetaDy G d Kt A := SCLarge.thetaDy_nonneg' G d Kt A
  have hWsum_nn : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW_nn z
  have hC1 : 2 * Cp ^ 2 ≤ max (2 * Cp ^ 2) 64 := le_max_left _ _
  have hC2 : (64 : ℝ) ≤ max (2 * Cp ^ 2) 64 := le_max_right _ _
  calc ∑ x ∈ X_bad, term x
      = (∑ x ∈ X_unret, term x) + (∑ x ∈ X_other, term x) := hsplit
    _ ≤ 2 * Cp ^ 2 * SCTransport.thetaDy G d Kt A + 64 * ∑ z, W z :=
        add_le_add hunret_le hother_le
    _ ≤ max (2 * Cp ^ 2) 64 * SCTransport.thetaDy G d Kt A +
          max (2 * Cp ^ 2) 64 * ∑ z, W z :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 htheta_nn)
          (mul_le_mul_of_nonneg_right hC2 hWsum_nn)
    _ = max (2 * Cp ^ 2) 64 * (SCTransport.thetaDy G d Kt A + ∑ z, W z) := by ring

end CritFPTAS.SCCutsUL.N
