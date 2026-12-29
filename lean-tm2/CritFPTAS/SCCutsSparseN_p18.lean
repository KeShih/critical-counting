import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCLargeBasic
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCProbDV

/-!
# CUTS-SPARSE node [P18]: linear combinations with unrelated depths (`proof/cuts.md:220–236`)

Proves `CritFPTAS.SCCutsSparse.N.p18_proof : P18Stmt d` (verbatim type of frozen `N.p18` in
`SCCutsSparseNodes.lean`) from [P18-SCALAR], [P17], [H10-BALL], [P9-BALL] and CUTS-PRE `P9ColStmt`.
Reuses `SCPositive.hcMu_nonneg`, `SCPositive.hcMu_sum_one`, `SCProb.hcMu_pos_iff`,
`SCLarge.sum_mu_exp_pos`, `SCLarge.thetaDy_nonneg'`, `SCPos0.greenLen_nonneg`,
`SimpleGraph.Reachable.exists_path_of_dist`, `exists_hasDerivAt_eq_slope`, `Finset.prod_add`,
`Real.sum_mul_le_sqrt_mul_sqrt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

section p18_aux

/-! ### Basic facts on `muC`, `sRow`, `Yrow`, `M0`, `pinSup` -/

private lemma p18_muC_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) : 0 ≤ SCCutsPre.muC G d σ :=
  SCPositive.hcMu_nonneg G (fun _ => (lamc_pos hd).le) σ

private lemma p18_muC_sum_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) : ∑ σ, SCCutsPre.muC G d σ = 1 :=
  SCPositive.hcMu_sum_one G (fun _ => (lamc_pos hd).le)

private lemma p18_muC_pos_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    0 < SCCutsPre.muC G d σ ↔ IsIndep G (SCProb.occSet σ) :=
  SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) σ

private lemma p18_muC_empty_pos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) : 0 < SCCutsPre.muC G d (fun _ => false) := by
  rw [p18_muC_pos_iff G hd]
  intro x hx
  simp [SCProb.occSet] at hx

private lemma p18_abs_condE_le {V : Type} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V) {f : (V → Bool) → ℝ}
    {M : ℝ} (hf : ∀ τ, |f τ| ≤ M) (σ : V → Bool) : |SCCutsPre.condE μ B f σ| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf σ)
  unfold SCCutsPre.condE
  set N := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0
  set D := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hD : 0 ≤ D := Finset.sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hN : |N| ≤ M * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hμ τ), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf τ) (hμ τ)
    · simp
  rcases hD.lt_or_eq with hDp | hD0
  · rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]; exact hN
  · rw [← hD0, div_zero, abs_zero]; exact hM

private lemma p18_sRow_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCCutsPre.muC G d) a x ∧ SCCutsPre.sRow (SCCutsPre.muC G d) a x ≤ 1 := by
  set μ := SCCutsPre.muC G d
  have hμ := p18_muC_nonneg G hd
  have hμ1 := p18_muC_sum_one G hd
  have hocc0 : ∀ (z : V) τ, 0 ≤ SCCutsPre.occB z τ := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) τ, SCCutsPre.occB z τ ≤ 1 := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ τ).lt_or_eq with hp | h0
    · have hI := (p18_muC_pos_iff G hd τ).1 hp
      have hnb : ¬ (τ a = true ∧ τ x = true) := fun ⟨ha, hx⟩ =>
        hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have : SCCutsPre.occB x τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ τ]
    · have h0' : μ τ = 0 := h0.symm
      rw [h0']; simp only [zero_mul]; linarith [hμ τ]
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    have hτ0 := p18_muC_empty_pos G hd
    have hsplit : ∀ τ, μ τ * SCCutsPre.occB a τ ≤ μ τ := fun τ => by
      nlinarith [hμ τ, hocc1 a τ]
    have h0 : μ (fun _ => false) * SCCutsPre.occB a (fun _ => false) < μ (fun _ => false) := by
      simp [SCCutsPre.occB]; exact hτ0
    exact Finset.sum_lt_sum (fun τ _ => hsplit τ) ⟨fun _ => false, Finset.mem_univ _, h0⟩
  have hden : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by linarith
  have hnum : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ τ) (hocc0 x τ)
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

private lemma p18_abs_Yrow_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) (τ : V → Bool) :
    |SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := p18_sRow_mem G hd hax
  unfold SCCutsPre.Yrow SCCutsPre.occB
  rw [abs_le]
  by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp [ha, hx] <;>
    constructor <;> linarith

private lemma p18_pinErr_le_pinSup {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {H : V → ℝ} {a x : V} (hax : G.Adj a x) (s : ℕ)
    {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) {π : Finset V → ℝ} (hπ : IsPinLaw H π) :
    pinErr G d a x s σ π ≤ pinSup G d H a x s := by
  refine le_csSup ⟨2, fun e he => ?_⟩ ⟨σ, π, hσ, hπ, rfl⟩
  obtain ⟨σ', π', -, hπ', rfl⟩ := he
  unfold pinErr
  calc ∑ S, π' S * |M0 G d a x s σ' - M0pin G d a x s S σ'|
      ≤ ∑ S, π' S * 2 := Finset.sum_le_sum fun S _ => by
        have h1 : |M0 G d a x s σ'| ≤ 1 :=
          p18_abs_condE_le (p18_muC_nonneg G hd) _ (p18_abs_Yrow_le_one G hd hax) σ'
        have h2 : |M0pin G d a x s S σ'| ≤ 1 :=
          p18_abs_condE_le (p18_muC_nonneg G hd) _ (p18_abs_Yrow_le_one G hd hax) σ'
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (hπ'.1 S)
    _ = 2 := by rw [← Finset.sum_mul, hπ'.2.1, one_mul]

/-! ### Product Bernoulli pin coupling (`cuts.md:229–231`) -/

section coupling

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Favored spin at `z`: `true` iff `0 ≤ a z`. -/
private def p18_fav (a : V → ℝ) (z : V) : Bool := decide (0 ≤ a z)

/-- Single-site pin probability given `σ`: `1 - exp(-|a z|)` when `σ z = fav z`, else `0`. -/
private def p18_pPin (a : V → ℝ) (σ : V → Bool) (z : V) : ℝ :=
  if σ z = p18_fav a z then 1 - Real.exp (-|a z|) else 0

/-- Independent pin law given `σ`. -/
private def p18_pinPi (a : V → ℝ) (σ : V → Bool) (S : Finset V) : ℝ :=
  (∏ z ∈ S, p18_pPin a σ z) * ∏ z ∈ univ \ S, (1 - p18_pPin a σ z)

/-- Configuration-independent weight after canceling the linear tilt against the no-pin factor. -/
private def p18_pinW (a : V → ℝ) (S : Finset V) : ℝ :=
  (∏ z ∈ S, Real.exp (a z * SCCutsPre.occB z (p18_fav a)) * (1 - Real.exp (-|a z|))) *
    ∏ z ∈ univ \ S, Real.exp (min (a z) 0)

/-- Exponent `Σ_z a_z σ_z + g(σ)`. -/
private def p18_linF (a : V → ℝ) (g : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  (∑ z, a z * SCCutsPre.occB z σ) + g σ

/-- Marginal probability of pin set `S` under `tilt μ (p18_linF a g)`. -/
private def p18_pinMarg (μ : (V → Bool) → ℝ) (a : V → ℝ) (g : (V → Bool) → ℝ)
    (S : Finset V) : ℝ :=
  ∑ σ, SCProb.tilt μ (p18_linF a g) σ * p18_pinPi a σ S

private lemma p18_pPin_mem (a : V → ℝ) (σ : V → Bool) (z : V) :
    0 ≤ p18_pPin a σ z ∧ p18_pPin a σ z ≤ 1 := by
  unfold p18_pPin
  split_ifs
  · have h1 : Real.exp (-|a z|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg (a z)])
    have h2 : 0 < Real.exp (-|a z|) := Real.exp_pos _
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma p18_pPin_le_min (a : V → ℝ) (σ : V → Bool) (z : V) :
    p18_pPin a σ z ≤ min 1 |a z| := by
  unfold p18_pPin
  split_ifs
  · refine le_min (by linarith [Real.exp_pos (-|a z|)]) ?_
    have := Real.add_one_le_exp (-|a z|)
    linarith
  · exact le_min zero_le_one (abs_nonneg _)

private lemma p18_sum_pinPi_eq_one (a : V → ℝ) (σ : V → Bool) :
    ∑ S : Finset V, p18_pinPi a σ S = 1 := by
  have h1 : (univ : Finset (Finset V)) = (univ : Finset V).powerset := by
    ext S; simp
  rw [h1]
  have h2 := Finset.prod_add (p18_pPin a σ) (fun z => 1 - p18_pPin a σ z) (univ : Finset V)
  have h3 : ∏ z ∈ (univ : Finset V), (p18_pPin a σ z + (1 - p18_pPin a σ z)) = 1 := by simp
  unfold p18_pinPi
  exact h2.symm.trans h3

private lemma p18_sum_pinPi_mem (a : V → ℝ) (σ : V → Bool) (z : V) :
    ∑ S ∈ univ.filter (fun S : Finset V => z ∈ S), p18_pinPi a σ S = p18_pPin a σ z := by
  have hnot : z ∉ (univ : Finset V).erase z := Finset.notMem_erase z univ
  have heq : univ.filter (fun S : Finset V => z ∈ S) =
      ((univ : Finset V).erase z).powerset.image (insert z) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro hz
      refine ⟨S.erase z, fun y hy => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy).1, Finset.mem_univ _⟩,
        Finset.insert_erase hz⟩
    · rintro ⟨T, -, rfl⟩
      exact Finset.mem_insert_self z T
  rw [heq, Finset.sum_image]
  · have hterm : ∀ T ∈ ((univ : Finset V).erase z).powerset,
        p18_pinPi a σ (insert z T) = p18_pPin a σ z *
          ((∏ y ∈ T, p18_pPin a σ y) * ∏ y ∈ (univ.erase z) \ T, (1 - p18_pPin a σ y)) := by
      intro T hT
      have hzT : z ∉ T := fun h => hnot (Finset.mem_powerset.1 hT h)
      have hsdiff : univ \ insert z T = univ.erase z \ T := by
        ext y; simp [and_comm]
      unfold p18_pinPi
      rw [Finset.prod_insert hzT, hsdiff]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h2 := Finset.prod_add (p18_pPin a σ) (fun y => 1 - p18_pPin a σ y) ((univ : Finset V).erase z)
    have h3 : ∏ y ∈ (univ : Finset V).erase z, (p18_pPin a σ y + (1 - p18_pPin a σ y)) = 1 := by simp
    rw [← h2, h3, mul_one]
  · intro T₁ hT₁ T₂ hT₂ h
    have hz1 : z ∉ T₁ := fun hm => hnot (Finset.mem_powerset.1 hT₁ hm)
    have hz2 : z ∉ T₂ := fun hm => hnot (Finset.mem_powerset.1 hT₂ hm)
    have := congrArg (fun s => s.erase z) h
    simpa [Finset.erase_insert hz1, Finset.erase_insert hz2] using this

private lemma p18_isPinLaw (a : V → ℝ) (H : V → ℝ) (hH : ∀ z, min 1 |a z| ≤ H z) (σ : V → Bool) :
    IsPinLaw H (p18_pinPi a σ) := by
  refine ⟨fun S => mul_nonneg (Finset.prod_nonneg fun z _ => (p18_pPin_mem a σ z).1)
      (Finset.prod_nonneg fun z _ => by linarith [(p18_pPin_mem a σ z).2]),
    p18_sum_pinPi_eq_one a σ, fun z => ?_⟩
  rw [p18_sum_pinPi_mem]
  exact (p18_pPin_le_min a σ z).trans (hH z)

private lemma p18_pinW_nonneg (a : V → ℝ) (S : Finset V) : 0 ≤ p18_pinW a S := by
  unfold p18_pinW
  refine mul_nonneg (Finset.prod_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le ?_)
    (Finset.prod_nonneg fun z _ => (Real.exp_pos _).le)
  have h1 : Real.exp (-|a z|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg (a z)])
  linarith

/-- Core cancellation: `exp(a_z σ_z) * (1 - p_pin(σ, z)) = exp(min(a_z, 0))` for every `σ_z`. -/
private lemma p18_unpinned_cancel (a : V → ℝ) (σ : V → Bool) (z : V) :
    Real.exp (a z * SCCutsPre.occB z σ) * (1 - p18_pPin a σ z) = Real.exp (min (a z) 0) := by
  unfold p18_pPin p18_fav SCCutsPre.occB
  by_cases ha : 0 ≤ a z
  · have hmin : min (a z) 0 = 0 := min_eq_right ha
    have habs : |a z| = a z := abs_of_nonneg ha
    rw [hmin, habs]
    cases hσ : σ z <;> simp [ha, ← Real.exp_add]
  · push Not at ha
    have hmin : min (a z) 0 = a z := min_eq_left ha.le
    have habs : |a z| = -a z := abs_of_neg ha
    rw [hmin, habs]
    have hnot : ¬ 0 ≤ a z := not_le.2 ha
    cases hσ : σ z <;> simp [hnot]

/-- Exact pin coupling identity: `exp(Σ a_z σ_z) * π(σ, S) = 1_{σ|_S = fav|_S} * W(S)`. -/
private lemma p18_exp_mul_pinPi (a : V → ℝ) (σ : V → Bool) (S : Finset V) :
    Real.exp (∑ z, a z * SCCutsPre.occB z σ) * p18_pinPi a σ S =
      if (∀ z ∈ S, σ z = p18_fav a z) then p18_pinW a S else 0 := by
  have hsplit : ∑ z : V, a z * SCCutsPre.occB z σ =
      (∑ z ∈ S, a z * SCCutsPre.occB z σ) + ∑ z ∈ univ \ S, a z * SCCutsPre.occB z σ := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  rw [hsplit, Real.exp_add, Real.exp_sum, Real.exp_sum]
  unfold p18_pinPi
  have hre : ((∏ z ∈ S, Real.exp (a z * SCCutsPre.occB z σ)) *
        ∏ z ∈ univ \ S, Real.exp (a z * SCCutsPre.occB z σ)) *
      ((∏ z ∈ S, p18_pPin a σ z) * ∏ z ∈ univ \ S, (1 - p18_pPin a σ z)) =
      (∏ z ∈ S, Real.exp (a z * SCCutsPre.occB z σ) * p18_pPin a σ z) *
        ∏ z ∈ univ \ S, Real.exp (a z * SCCutsPre.occB z σ) * (1 - p18_pPin a σ z) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [hre]
  split_ifs with hagree
  · unfold p18_pinW
    congr 1
    · refine Finset.prod_congr rfl fun z hz => ?_
      have hsz := hagree z hz
      unfold p18_pPin SCCutsPre.occB
      rw [if_pos hsz, hsz]
    · exact Finset.prod_congr rfl fun z _ => p18_unpinned_cancel a σ z
  · push Not at hagree
    obtain ⟨z, hzS, hne⟩ := hagree
    have h0 : ∏ y ∈ S, Real.exp (a y * SCCutsPre.occB y σ) * p18_pPin a σ y = 0 :=
      Finset.prod_eq_zero hzS (by unfold p18_pPin; rw [if_neg hne, mul_zero])
    rw [h0, zero_mul]

/-- Conditioning `pinLaw μ S σ0` on `B` agrees with conditioning `μ` on `B ∪ S` when `τ|_S = σ0|_S`. -/
private lemma p18_condE_pinLaw {μ : (V → Bool) → ℝ} {S B : Finset V} {σ0 τ : V → Bool}
    (hM : 0 < pinMass μ S σ0) (hagree : ∀ z ∈ S, τ z = σ0 z) (f : (V → Bool) → ℝ) :
    SCCutsPre.condE (pinLaw μ S σ0) B f τ = SCCutsPre.condE μ (B ∪ S) f τ := by
  unfold SCCutsPre.condE pinLaw
  have hiff : ∀ η : V → Bool, ((∀ z ∈ B, η z = τ z) ∧ (∀ z ∈ S, η z = σ0 z)) ↔
      (∀ z ∈ B ∪ S, η z = τ z) := fun η => by
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ z (hz | hz)
      · exact h1 z hz
      · rw [h2 z hz, hagree z hz]
    · intro h
      exact ⟨fun z hz => h z (Or.inl hz), fun z hz => (h z (Or.inr hz)).trans (hagree z hz)⟩
  have hnum : (∑ η, if (∀ z ∈ B, η z = τ z) then
        (if (∀ z ∈ S, η z = σ0 z) then μ η / pinMass μ S σ0 else 0) * f η else 0) =
      (pinMass μ S σ0)⁻¹ * ∑ η, if (∀ z ∈ B ∪ S, η z = τ z) then μ η * f η else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hB : ∀ z ∈ B, η z = τ z <;> by_cases hS : ∀ z ∈ S, η z = σ0 z
    · have hU := (hiff η).1 ⟨hB, hS⟩
      rw [if_pos hB, if_pos hS, if_pos hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hS ((hiff η).2 h).2
      rw [if_pos hB, if_neg hS, if_neg hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hB ((hiff η).2 h).1
      rw [if_neg hB, if_neg hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hB ((hiff η).2 h).1
      rw [if_neg hB, if_neg hU]; ring
  have hden : (∑ η, if (∀ z ∈ B, η z = τ z) then
        (if (∀ z ∈ S, η z = σ0 z) then μ η / pinMass μ S σ0 else 0) else 0) =
      (pinMass μ S σ0)⁻¹ * ∑ η, if (∀ z ∈ B ∪ S, η z = τ z) then μ η else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hB : ∀ z ∈ B, η z = τ z <;> by_cases hS : ∀ z ∈ S, η z = σ0 z
    · have hU := (hiff η).1 ⟨hB, hS⟩
      rw [if_pos hB, if_pos hS, if_pos hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hS ((hiff η).2 h).2
      rw [if_pos hB, if_neg hS, if_neg hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hB ((hiff η).2 h).1
      rw [if_neg hB, if_neg hU]; ring
    · have hU : ¬ ∀ z ∈ B ∪ S, η z = τ z := fun h => hB ((hiff η).2 h).1
      rw [if_neg hB, if_neg hU]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hM.ne')]

/-- Shifting the tilt exponent by a constant leaves `SCProb.tilt` unchanged. -/
private lemma p18_tilt_add_const {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (c : ℝ) (F : Ω → ℝ) :
    SCProb.tilt μ (fun ω => c + F ω) = SCProb.tilt μ F := by
  funext ω
  unfold SCProb.tilt
  have h1 : μ ω * Real.exp (c + F ω) = Real.exp c * (μ ω * Real.exp (F ω)) := by
    rw [Real.exp_add]; ring
  have h2 : ∑ ω', μ ω' * Real.exp (c + F ω') = Real.exp c * ∑ ω', μ ω' * Real.exp (F ω') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω' _ => by rw [Real.exp_add]; ring
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Disintegration of the joint spin-pin law `ν(σ) π(σ, S)` into `q(S) * tilt(pinLaw μ S fav, g)(σ)`. -/
private lemma p18_disintegrate (μ : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (a : V → ℝ) (g : (V → Bool) → ℝ) :
    (∀ S, 0 ≤ p18_pinMarg μ a g S) ∧
    (∑ S, p18_pinMarg μ a g S = 1) ∧
    (∀ S, 0 < p18_pinMarg μ a g S → 0 < pinMass μ S (p18_fav a) ∧
      ∀ σ, SCProb.tilt μ (p18_linF a g) σ * p18_pinPi a σ S =
        p18_pinMarg μ a g S * SCProb.tilt (pinLaw μ S (p18_fav a)) g σ) ∧
    (∀ S, p18_pinMarg μ a g S = 0 →
      ∀ σ, SCProb.tilt μ (p18_linF a g) σ * p18_pinPi a σ S = 0) := by
  set F := p18_linF a g with hFdef
  set ν := SCProb.tilt μ F with hνdef
  have hZF : 0 < ∑ τ, μ τ * Real.exp (F τ) := SCLarge.sum_mu_exp_pos hμ hμ1 F
  have hν0 : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZF.le
  have hν1 : ∑ σ, ν σ = 1 := by
    simp only [hνdef, SCProb.tilt]; rw [← Finset.sum_div, div_self hZF.ne']
  have hπ0 : ∀ σ S, 0 ≤ p18_pinPi a σ S := fun σ S =>
    mul_nonneg (Finset.prod_nonneg fun z _ => (p18_pPin_mem a σ z).1)
      (Finset.prod_nonneg fun z _ => by linarith [(p18_pPin_mem a σ z).2])
  have hq0 : ∀ S, 0 ≤ p18_pinMarg μ a g S := fun S =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hν0 σ) (hπ0 σ S)
  have hq1 : ∑ S, p18_pinMarg μ a g S = 1 := by
    unfold p18_pinMarg
    rw [Finset.sum_comm]
    calc ∑ σ, ∑ S, ν σ * p18_pinPi a σ S
        = ∑ σ, ν σ * ∑ S, p18_pinPi a σ S := Finset.sum_congr rfl fun σ _ => (Finset.mul_sum ..).symm
      _ = ∑ σ, ν σ := Finset.sum_congr rfl fun σ _ => by rw [p18_sum_pinPi_eq_one, mul_one]
      _ = 1 := hν1
  have hjoint : ∀ S σ, ν σ * p18_pinPi a σ S =
      (p18_pinW a S / ∑ τ, μ τ * Real.exp (F τ)) *
        (if (∀ z ∈ S, σ z = p18_fav a z) then μ σ * Real.exp (g σ) else 0) := by
    intro S σ
    simp only [hνdef, SCProb.tilt, hFdef, p18_linF]
    have h1 : μ σ * Real.exp ((∑ z, a z * SCCutsPre.occB z σ) + g σ) /
          (∑ τ, μ τ * Real.exp ((∑ z, a z * SCCutsPre.occB z τ) + g τ)) * p18_pinPi a σ S =
        (Real.exp (∑ z, a z * SCCutsPre.occB z σ) * p18_pinPi a σ S) *
          (μ σ * Real.exp (g σ)) /
            (∑ τ, μ τ * Real.exp ((∑ z, a z * SCCutsPre.occB z τ) + g τ)) := by
      rw [Real.exp_add]; ring
    rw [h1, p18_exp_mul_pinPi]
    split_ifs <;> ring
  refine ⟨hq0, hq1, ?_, ?_⟩
  · intro S hqS
    set Zg := ∑ τ, if (∀ z ∈ S, τ z = p18_fav a z) then μ τ * Real.exp (g τ) else 0 with hZg
    have hq_eq : p18_pinMarg μ a g S = (p18_pinW a S / ∑ τ, μ τ * Real.exp (F τ)) * Zg := by
      unfold p18_pinMarg
      simp only [← hFdef, ← hνdef, hjoint, ← Finset.mul_sum, hZg]
    have hZg0 : 0 ≤ Zg := Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact mul_nonneg (hμ τ) (Real.exp_pos _).le
      · exact le_rfl
    have hZg_pos : 0 < Zg := by
      rcases hZg0.eq_or_lt with h0 | hp
      · rw [← h0, mul_zero] at hq_eq; linarith
      · exact hp
    have hM_pos : 0 < pinMass μ S (p18_fav a) := by
      by_contra hneg
      have hM0 : pinMass μ S (p18_fav a) = 0 :=
        le_antisymm (not_lt.1 hneg) (Finset.sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ])
      have hzero : ∀ τ, (if (∀ z ∈ S, τ z = p18_fav a z) then μ τ else 0) = 0 := fun τ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ => by split_ifs <;> simp [hμ τ']).1 hM0 τ
          (Finset.mem_univ τ)
      have : Zg = 0 := Finset.sum_eq_zero fun τ _ => by
        have hτ := hzero τ
        split_ifs at hτ ⊢
        · rw [hτ, zero_mul]
        · rfl
      linarith
    refine ⟨hM_pos, fun σ => ?_⟩
    have htilt_eq : SCProb.tilt (pinLaw μ S (p18_fav a)) g σ =
        (if (∀ z ∈ S, σ z = p18_fav a z) then μ σ * Real.exp (g σ) else 0) / Zg := by
      unfold SCProb.tilt pinLaw
      have hnum : (if (∀ z ∈ S, σ z = p18_fav a z) then μ σ / pinMass μ S (p18_fav a) else 0) *
            Real.exp (g σ) =
          (pinMass μ S (p18_fav a))⁻¹ *
            (if (∀ z ∈ S, σ z = p18_fav a z) then μ σ * Real.exp (g σ) else 0) := by
        split_ifs <;> ring
      have hden : (∑ τ, (if (∀ z ∈ S, τ z = p18_fav a z) then μ τ / pinMass μ S (p18_fav a) else 0) *
            Real.exp (g τ)) = (pinMass μ S (p18_fav a))⁻¹ * Zg := by
        rw [hZg, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
      rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hM_pos.ne')]
    rw [hjoint S σ, hq_eq, htilt_eq]
    field_simp [hZg_pos.ne']
  · intro S hqS σ
    exact (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => mul_nonneg (hν0 τ) (hπ0 τ S)).1 hqS σ
      (Finset.mem_univ σ)

end coupling

/-! ### Flip differences under pinning, linearity, and `ℓ²` norm bounds -/

private lemma p18_abs_flipDiff_pinLaw_le {V : Type} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} {S : Finset V} {σ0 : V → Bool} (hM : 0 < pinMass μ S σ0)
    (g : (V → Bool) → ℝ) (u : V) (τ : V → Bool) :
    |SCCutsPre.flipDiff (pinLaw μ S σ0) g u τ| ≤ |SCCutsPre.flipDiff μ g u τ| := by
  unfold SCCutsPre.flipDiff
  have hpos : ∀ η, 0 < pinLaw μ S σ0 η → 0 < μ η := by
    intro η hη
    unfold pinLaw at hη
    split_ifs at hη with h
    · exact (div_pos_iff_of_pos_right hM).1 hη
    · linarith
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨hpos _ h1.1, hpos _ h1.2⟩
  · simp
  · simp

private lemma p18_flipDiff_sum {V : Type*} [Fintype V] [DecidableEq V] {α : Type*}
    (μ : (V → Bool) → ℝ) (s : Finset α) (f : α → (V → Bool) → ℝ) (u : V) (τ : V → Bool) :
    SCCutsPre.flipDiff μ (fun σ => ∑ a ∈ s, f a σ) u τ =
      ∑ a ∈ s, SCCutsPre.flipDiff μ (f a) u τ := by
  unfold SCCutsPre.flipDiff
  split_ifs
  · rw [Finset.sum_sub_distrib]
  · simp

private lemma p18_flipDiff_smul {V : Type*} [Fintype V] [DecidableEq V]
    (μ : (V → Bool) → ℝ) (c : ℝ) (f : (V → Bool) → ℝ) (u : V) (τ : V → Bool) :
    SCCutsPre.flipDiff μ (fun σ => c * f σ) u τ = c * SCCutsPre.flipDiff μ f u τ := by
  unfold SCCutsPre.flipDiff
  split_ifs <;> ring

private lemma p18_sqrt_sum_sq_add {V : Type*} [Fintype V] (a b : V → ℝ) :
    Real.sqrt (∑ u, (a u + b u) ^ 2) ≤ Real.sqrt (∑ u, a u ^ 2) + Real.sqrt (∑ u, b u ^ 2) := by
  have ha : 0 ≤ ∑ u, a u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hb : 0 ≤ ∑ u, b u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset V) a b
  have hexp : ∑ u, (a u + b u) ^ 2 =
      (∑ u, a u ^ 2) + 2 * (∑ u, a u * b u) + ∑ u, b u ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith

private lemma p18_sqrt_sum_sq_finset_sum {V α : Type*} [Fintype V] [DecidableEq α]
    (s : Finset α) (D : α → V → ℝ) :
    Real.sqrt (∑ u, (∑ k ∈ s, D k u) ^ 2) ≤ ∑ k ∈ s, Real.sqrt (∑ u, D k u ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hfun : ∀ u, (∑ j ∈ insert k s, D j u) ^ 2 = (D k u + ∑ j ∈ s, D j u) ^ 2 := fun u => by
      rw [Finset.sum_insert hks]
    simp_rw [hfun]
    rw [Finset.sum_insert hks]
    exact (p18_sqrt_sum_sq_add (D k) (fun u => ∑ j ∈ s, D j u)).trans
      (add_le_add le_rfl ih)

private lemma p18_group_l2_from_p9 {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (Γ : ι → V → ℝ) (hΓ : ∀ i u, 0 ≤ Γ i u) (v : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hbil : ∀ w : V → ℝ, ∑ i ∈ J, ∑ u, |v i| * Γ i u * |w u| ≤
      c * Real.sqrt (∑ i ∈ J, v i ^ 2) * Real.sqrt (∑ u, w u ^ 2)) :
    Real.sqrt (∑ u, (∑ i ∈ J, |v i| * Γ i u) ^ 2) ≤ c * Real.sqrt (∑ i ∈ J, v i ^ 2) := by
  set D : V → ℝ := fun u => ∑ i ∈ J, |v i| * Γ i u with hD
  have hD0 : ∀ u, 0 ≤ D u := fun u => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hΓ i u)
  set S := ∑ u, D u ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => sq_nonneg _
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hc (Real.sqrt_nonneg _)
  · have h := hbil D
    have hl : ∑ i ∈ J, ∑ u, |v i| * Γ i u * |D u| = S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [abs_of_nonneg (hD0 u), sq, hD, Finset.sum_mul]
    rw [hl, ← Real.mul_self_sqrt hS0] at h
    exact le_of_mul_le_mul_right h hpos

/-! ### Ball interior to `Walks.greenLen` -/

private lemma p18_ballInt_greenLen {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (x u : V) {s R : ℕ} (hu : u ∈ ballInt G x s) (hsR : s ≤ 2 * R) :
    ((d : ℝ)⁻¹) ^ G.dist x u ≤ ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k x u := by
  unfold ballInt at hu
  rw [Finset.mem_image] at hu
  obtain ⟨γ, hγ, hlast⟩ := hu
  rw [Finset.mem_filter] at hγ
  obtain ⟨hpf, hlen⟩ := hγ
  obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hpf
  have hne : γ ≠ [] := by rintro rfl; simp at hhead
  have hhead' : γ.head hne = x := by
    rw [List.head?_eq_some_head hne] at hhead; simpa using hhead
  have hlast_eq : ∀ (l : List V) (hl : l ≠ []), l.getLast hl = l.getLastD x := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b rest => exact ih (List.cons_ne_nil b rest)
  have hlast' : γ.getLast hne = u := (hlast_eq γ hne).trans hlast
  let w : G.Walk x u := (SimpleGraph.Walk.ofSupport γ hne hch).copy hhead' hlast'
  have hreach : G.Reachable x u := ⟨w⟩
  have hdist_le : G.dist x u ≤ 2 * R := by
    have h1 : G.dist x u ≤ w.length := SimpleGraph.dist_le w
    have h2 : w.length = γ.length - 1 := by simp [w]
    omega
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  let q : G.Path x u := ⟨p, hp_path⟩
  have hq_mem : q ∈ (univ : Finset (G.Path x u)).filter (fun r => r.1.length = G.dist x u) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ q, hp_len⟩
  have hle1 : ((d : ℝ)⁻¹) ^ G.dist x u ≤ Walks.greenLen G d (G.dist x u) x u := by
    unfold Walks.greenLen
    calc ((d : ℝ)⁻¹) ^ G.dist x u = ((d : ℝ)⁻¹) ^ q.1.length := by rw [hp_len]
      _ ≤ ∑ r ∈ (univ : Finset (G.Path x u)).filter (fun r => r.1.length = G.dist x u),
            ((d : ℝ)⁻¹) ^ r.1.length :=
          Finset.single_le_sum (f := fun r : G.Path x u => ((d : ℝ)⁻¹) ^ r.1.length)
            (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hq_mem
  have hle2 : Walks.greenLen G d (G.dist x u) x u ≤
      ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k x u :=
    Finset.single_le_sum (fun k _ => SCPos0.greenLen_nonneg G d k x u)
      (Finset.mem_range.2 (by omega))
  exact hle1.trans hle2

/-! ### Log-MGF interpolation via MVT -/

private lemma p18_logMGF_interp_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (A B : Ω → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ ω, SCProb.tilt μ (fun ω' => A ω' + t * B ω') ω * B ω ≤ M) :
    Real.log (∑ ω, μ ω * Real.exp (A ω + B ω)) - Real.log (∑ ω, μ ω * Real.exp (A ω)) ≤ M := by
  set Z : ℝ → ℝ := fun t => ∑ ω, μ ω * Real.exp (A ω + t * B ω) with hZ
  set Z' : ℝ → ℝ := fun t => ∑ ω, μ ω * Real.exp (A ω + t * B ω) * B ω with hZ'
  set ψ : ℝ → ℝ := fun t => Real.log (Z t) with hψ
  have hZpos : ∀ t, 0 < Z t := fun t => SCLarge.sum_mu_exp_pos hμ hμ1 (fun ω => A ω + t * B ω)
  have hZd : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    have h : ∀ ω ∈ (univ : Finset Ω),
        HasDerivAt (fun s => μ ω * Real.exp (A ω + s * B ω))
          (μ ω * Real.exp (A ω + t * B ω) * B ω) t := fun ω _ => by
      have h1 : HasDerivAt (fun s => A ω + s * B ω) (B ω) t := by
        simpa using ((hasDerivAt_id t).mul_const (B ω)).const_add (A ω)
      exact (h1.exp.const_mul (μ ω)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  have hψd : ∀ t, HasDerivAt ψ (Z' t / Z t) t := fun t => (hZd t).log (hZpos t).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t => Z' t / Z t)
    (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hψd t).continuousAt.continuousWithinAt)
    (fun t _ => hψd t)
  have hψ0 : ψ 0 = Real.log (∑ ω, μ ω * Real.exp (A ω)) := by simp [hψ, hZ]
  have hψ1 : ψ 1 = Real.log (∑ ω, μ ω * Real.exp (A ω + B ω)) := by simp [hψ, hZ]
  have hderiv_eq : Z' c / Z c =
      ∑ ω, SCProb.tilt μ (fun ω' => A ω' + c * B ω') ω * B ω := by
    simp only [hZ', hZ, SCProb.tilt]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hsub : ψ 1 - ψ 0 = Z' c / Z c := by
    have := hslope; norm_num at this; linarith
  rw [← hψ1, ← hψ0, hsub, hderiv_eq]
  exact hM c ⟨hc.1.le, hc.2.le⟩

/-! ### Dyadic Schur sum (`cuts.md:235–236`) -/

private lemma p18_inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ (3 : ℝ) / 4 := by
  have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [inv_le_comm₀ h1 (by norm_num)]
  rw [show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num]
  have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma p18_geom_sum_inv_sqrt_two (m : ℕ) :
    ∑ j ∈ range m, ((Real.sqrt 2)⁻¹) ^ j ≤ 4 := by
  have h1 : ∑ j ∈ range m, ((Real.sqrt 2)⁻¹) ^ j ≤ ∑ j ∈ range m, ((3 : ℝ) / 4) ^ j :=
    Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (by positivity) p18_inv_sqrt_two_le j
  have h2 : ∑ j ∈ range m, ((3 : ℝ) / 4) ^ j = (1 - ((3 : ℝ) / 4) ^ m) / (1 - (3 : ℝ) / 4) := by
    have := geom_sum_eq (by norm_num : (3 : ℝ) / 4 ≠ 1) m
    rw [this]; ring
  have h3 : (1 - ((3 : ℝ) / 4) ^ m) / (1 - (3 : ℝ) / 4) ≤ 4 := by
    have hp : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ m := by positivity
    have e : (1 - ((3 : ℝ) / 4) ^ m) / (1 - (3 : ℝ) / 4) = 4 * (1 - ((3 : ℝ) / 4) ^ m) := by ring
    linarith
  exact h1.trans (h2 ▸ h3)

private lemma p18_sqrt_two_pow_ratio {r k : ℕ} (hrk : r ≤ k) :
    Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k) = ((Real.sqrt 2)⁻¹) ^ (k - r) := by
  have hpow : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  rw [hpow r, hpow k]
  have hk : k = r + (k - r) := (Nat.add_sub_cancel' hrk).symm
  conv_lhs => rw [hk]
  rw [pow_add, inv_pow, div_mul_eq_div_div, div_self (by positivity : Real.sqrt 2 ^ r ≠ 0), one_div]

private lemma p18_dyadic_schur (N : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∑ r ∈ range N, ∑ k ∈ Ico r N,
        (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (a r * a k) ≤
      4 * ∑ r ∈ range N, a r ^ 2 := by
  set ρ := (Real.sqrt 2)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hpt : ∀ r ∈ range N, ∀ k ∈ Ico r N,
      (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (a r * a k) ≤
        (1 / 2) * (ρ ^ (k - r) * a r ^ 2) + (1 / 2) * (ρ ^ (k - r) * a k ^ 2) := by
    intro r _ k hk
    rw [p18_sqrt_two_pow_ratio (Finset.mem_Ico.1 hk).1]
    have hpow0 : 0 ≤ ρ ^ (k - r) := pow_nonneg hρ0 _
    have ham : a r * a k ≤ (1 / 2) * a r ^ 2 + (1 / 2) * a k ^ 2 := by
      nlinarith [sq_nonneg (a r - a k)]
    nlinarith [mul_le_mul_of_nonneg_left ham hpow0]
  have h1 : ∑ r ∈ range N, ∑ k ∈ Ico r N,
        (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (a r * a k) ≤
      (1 / 2) * (∑ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a r ^ 2) +
        (1 / 2) * (∑ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a k ^ 2) := by
    calc _ ≤ ∑ r ∈ range N, ∑ k ∈ Ico r N,
            ((1 / 2) * (ρ ^ (k - r) * a r ^ 2) + (1 / 2) * (ρ ^ (k - r) * a k ^ 2)) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun k hk => hpt r hr k hk
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS1 : ∑ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a r ^ 2 ≤
      4 * ∑ r ∈ range N, a r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ k ∈ Ico r N, ρ ^ (k - r) = ∑ j ∈ range (N - r), ρ ^ j := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (p18_geom_sum_inv_sqrt_two (N - r)) (sq_nonneg _)
  have hS2 : ∑ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a k ^ 2 ≤
      4 * ∑ k ∈ range N, a k ^ 2 := by
    have hswap : ∑ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a k ^ 2 =
        ∑ k ∈ range N, ∑ r ∈ range (k + 1), ρ ^ (k - r) * a k ^ 2 := by
      have hL : ∀ r ∈ range N, ∑ k ∈ Ico r N, ρ ^ (k - r) * a k ^ 2 =
          ∑ k ∈ range N, if r ≤ k then ρ ^ (k - r) * a k ^ 2 else 0 := fun r _ => by
        rw [← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      have hR : ∀ k ∈ range N, ∑ r ∈ range (k + 1), ρ ^ (k - r) * a k ^ 2 =
          ∑ r ∈ range N, if r ≤ k then ρ ^ (k - r) * a k ^ 2 else 0 := fun k hk => by
        rw [← Finset.sum_filter]
        congr 1; ext r
        have hkN := Finset.mem_range.1 hk
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k hk => (hR k hk).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ r ∈ range (k + 1), ρ ^ (k - r) = ∑ j ∈ range (k + 1), ρ ^ j := by
      have hrev := Finset.sum_range_reflect (fun j => ρ ^ j) (k + 1)
      simpa using hrev
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (p18_geom_sum_inv_sqrt_two (k + 1)) (sq_nonneg _)
  linarith

/-! ### Modular sublemmas for the main proof -/

/-- The common pin envelope `H_z = min(1, α_z)`: values in `[0, 1]`, supported on `nbSet G A`,
and `‖H‖₂² ≤ 2 (d + 2) m ‖v‖₂²`. -/
private lemma p18_env_facts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kt : ℝ} {A : Finset V} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : BallRows V ι) (J : Finset ι) (hBOK : BallRowsOK G d Kt A m B J) (v : ι → ℝ) :
    let α : V → ℝ := fun z =>
      (∑ i ∈ J.filter (fun i => B.a i = z), |v i|) +
        (∑ i ∈ J.filter (fun i => B.x i = z), |v i|)
    let H : V → ℝ := fun z => min 1 (α z)
    (∀ z, 0 ≤ H z ∧ H z ≤ 1) ∧
    (∀ z, z ∉ nbSet G A → H z = 0) ∧
    (∑ z, H z ^ 2 ≤ 2 * ((d : ℝ) + 2) * (m : ℝ) * ∑ i ∈ J, v i ^ 2) := by
  intro α H
  have hα0 : ∀ z, 0 ≤ α z := fun z =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hHmem : ∀ z, 0 ≤ H z ∧ H z ≤ 1 := fun z => ⟨le_min zero_le_one (hα0 z), min_le_left _ _⟩
  have hHsupp : ∀ z, z ∉ nbSet G A → H z = 0 := by
    intro z hz
    have hfa : J.filter (fun i => B.a i = z) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i hi h => hz ?_
      unfold nbSet nbClosed
      refine Finset.mem_biUnion.2 ⟨B.x i, (hBOK.1 i hi).2.1, ?_⟩
      rw [← h]
      exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 (hBOK.1 i hi).1.symm)
    have hfx : J.filter (fun i => B.x i = z) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i hi h => hz ?_
      unfold nbSet nbClosed
      refine Finset.mem_biUnion.2 ⟨B.x i, (hBOK.1 i hi).2.1, ?_⟩
      rw [← h]; exact Finset.mem_insert_self _ _
    have hαz : α z = 0 := by simp [α, hfa, hfx]
    simp [H, hαz]
  have hcard_a : ∀ z, (J.filter (fun i => B.a i = z)).card ≤ (d + 1) * m := by
    intro z
    have hmaps : ((J.filter (fun i => B.a i = z) : Finset ι) : Set ι).MapsTo B.x
        (G.neighborFinset z) := by
      intro i hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← hi.2]
      exact (hBOK.1 i hi.1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ y ∈ G.neighborFinset z, ((J.filter (fun i => B.a i = z)).filter (fun i => B.x i = y)).card
        ≤ ∑ _y ∈ G.neighborFinset z, m := Finset.sum_le_sum fun y _ =>
          (Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩).trans (hBOK.2 y)
      _ = (G.neighborFinset z).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ = G.degree z * m := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (d + 1) * m := Nat.mul_le_mul_right m (hdeg z)
  have hpt : ∀ z, H z ^ 2 ≤
      2 * (((d : ℝ) + 1) * (m : ℝ)) * (∑ i ∈ J.filter (fun i => B.a i = z), v i ^ 2) +
      2 * (m : ℝ) * (∑ i ∈ J.filter (fun i => B.x i = z), v i ^ 2) := by
    intro z
    set Sa := ∑ i ∈ J.filter (fun i => B.a i = z), |v i|
    set Sx := ∑ i ∈ J.filter (fun i => B.x i = z), |v i|
    have hHle : H z ^ 2 ≤ α z ^ 2 :=
      pow_le_pow_left₀ (hHmem z).1 (min_le_right _ _) 2
    have hcs_a : Sa ^ 2 ≤ (((d : ℝ) + 1) * (m : ℝ)) *
        ∑ i ∈ J.filter (fun i => B.a i = z), v i ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := J.filter (fun i => B.a i = z)) (f := fun i => |v i|)
      simp only [sq_abs] at h1
      have h2 : ((J.filter (fun i => B.a i = z)).card : ℝ) ≤ ((d : ℝ) + 1) * (m : ℝ) := by
        exact_mod_cast hcard_a z
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs_x : Sx ^ 2 ≤ (m : ℝ) * ∑ i ∈ J.filter (fun i => B.x i = z), v i ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := J.filter (fun i => B.x i = z)) (f := fun i => |v i|)
      simp only [sq_abs] at h1
      have h2 : ((J.filter (fun i => B.x i = z)).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hBOK.2 z
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsq : α z ^ 2 ≤ 2 * Sa ^ 2 + 2 * Sx ^ 2 := by
      change (Sa + Sx) ^ 2 ≤ _
      nlinarith [sq_nonneg (Sa - Sx)]
    nlinarith
  have hsum_a : ∑ z : V, ∑ i ∈ J.filter (fun i => B.a i = z), v i ^ 2 = ∑ i ∈ J, v i ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => v i ^ 2)
  have hsum_x : ∑ z : V, ∑ i ∈ J.filter (fun i => B.x i = z), v i ^ 2 = ∑ i ∈ J, v i ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => v i ^ 2)
  refine ⟨hHmem, hHsupp, ?_⟩
  calc ∑ z, H z ^ 2
      ≤ ∑ z, (2 * (((d : ℝ) + 1) * (m : ℝ)) * (∑ i ∈ J.filter (fun i => B.a i = z), v i ^ 2) +
          2 * (m : ℝ) * (∑ i ∈ J.filter (fun i => B.x i = z), v i ^ 2)) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = 2 * (((d : ℝ) + 1) * (m : ℝ)) * (∑ z, ∑ i ∈ J.filter (fun i => B.a i = z), v i ^ 2) +
        2 * (m : ℝ) * (∑ z, ∑ i ∈ J.filter (fun i => B.x i = z), v i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * ((d : ℝ) + 2) * (m : ℝ) * ∑ i ∈ J, v i ^ 2 := by rw [hsum_a, hsum_x]; ring

/-- Dyadic group equivalence `Nat.log 2 (B.s i) = k ↔ 2^k ≤ B.s i < 2 * 2^k` on `J`. -/
private lemma p18_grp_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {Kt : ℝ} {A : Finset V} {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (B : BallRows V ι) (J : Finset ι) (hBOK : BallRowsOK G d Kt A m B J)
    (k : ℕ) :
    J.filter (fun i => Nat.log 2 (B.s i) = k) =
      J.filter (fun i => 2 ^ k ≤ B.s i ∧ B.s i < 2 * 2 ^ k) := by
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hk⟩
    have hs2 : 2 ≤ B.s i := (hBOK.1 i hi).2.2.1
    have hs0 : B.s i ≠ 0 := by omega
    refine ⟨hi, ?_, ?_⟩
    · rw [← hk]; exact Nat.pow_log_le_self 2 hs0
    · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (B.s i)
      rw [hk, pow_succ'] at hlt; exact hlt
  · rintro ⟨hi, h1, h2⟩
    have hs2 : 2 ≤ B.s i := (hBOK.1 i hi).2.2.1
    have hge : k ≤ Nat.log 2 (B.s i) := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h1
    have hlt : Nat.log 2 (B.s i) < k + 1 :=
      Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ']; exact h2)
    exact ⟨hi, by omega⟩

/-- Deterministic `ℓ²` gradient bound on `g` at every assignment `τ`, from [P9-BALL]. -/
private lemma p18_grad_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {Kt : ℝ} {A : Finset V} {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (B : BallRows V ι) (J : Finset ι) (hBOK : BallRowsOK G d Kt A m B J)
    (v : ι → ℝ) {C9 : ℝ} (hC9 : 0 ≤ C9)
    (h9_inst : ∀ (R : ℕ), 1 ≤ R → ∀ (σ : V → Bool) (u : ι → ℝ) (w : V → ℝ),
      ∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), ∑ y,
          |u i| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| *
            |w y| ≤
        C9 / Real.sqrt R * Real.sqrt (∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), u i ^ 2) *
          Real.sqrt (∑ y, w y ^ 2))
    {N r : ℕ} (hrN : r < N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (τ : V → Bool) :
    let grp : ℕ → Finset ι := fun k => J.filter (fun i => Nat.log 2 (B.s i) = k)
    let M : ι → (V → Bool) → ℝ := fun i σ => M0 G d (B.a i) (B.x i) (B.s i) σ
    let g : (V → Bool) → ℝ := fun σ =>
      (∑ k ∈ Ico (r + 1) N, ∑ i ∈ grp k, v i * M i σ) + t * ∑ i ∈ grp r, v i * M i σ
    ∑ u, SCCutsPre.flipDiff (SCCutsPre.muC G d) g u τ ^ 2 ≤
      (C9 * ∑ k ∈ Ico r N, (1 / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i ∈ grp k, v i ^ 2)) ^ 2 := by
  intro grp M g
  set μ := SCCutsPre.muC G d
  let D : ℕ → V → ℝ := fun k u => ∑ i ∈ grp k, |v i| * |SCCutsPre.flipDiff μ (M i) u τ|
  have hflip_g : ∀ u, |SCCutsPre.flipDiff μ g u τ| ≤ ∑ k ∈ Ico r N, D k u := by
    intro u
    have heq_g : g = fun σ =>
        ∑ k ∈ Ico r N, ∑ i ∈ grp k, (if k = r then t * v i else v i) * M i σ := by
      funext σ
      dsimp only [g]
      rw [Finset.sum_eq_sum_Ico_succ_bot hrN, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [if_pos rfl]; ring
      · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => ?_
        have hne : k ≠ r := by have := (Finset.mem_Ico.1 hk).1; omega
        rw [if_neg hne]
    rw [heq_g, p18_flipDiff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [p18_flipDiff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [p18_flipDiff_smul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    · exact le_rfl
  have hDk_l2 : ∀ k ∈ Ico r N,
      Real.sqrt (∑ u, D k u ^ 2) ≤
        (C9 / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i ∈ grp k, v i ^ 2) := by
    intro k _
    refine p18_group_l2_from_p9 (grp k) (fun i u => |SCCutsPre.flipDiff μ (M i) u τ|)
      (fun _ _ => abs_nonneg _) v (by positivity) fun w => ?_
    have h9k := h9_inst (2 ^ k) Nat.one_le_two_pow τ v w
    rw [← p18_grp_eq G B J hBOK k] at h9k
    simpa [grp, M, μ] using h9k
  have hsq_le : Real.sqrt (∑ u, SCCutsPre.flipDiff μ g u τ ^ 2) ≤
      C9 * ∑ k ∈ Ico r N, (1 / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i ∈ grp k, v i ^ 2) := by
    calc Real.sqrt (∑ u, SCCutsPre.flipDiff μ g u τ ^ 2)
        ≤ Real.sqrt (∑ u, (∑ k ∈ Ico r N, D k u) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ => ?_)
          rw [← sq_abs (SCCutsPre.flipDiff μ g u τ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hflip_g u) 2
      _ ≤ ∑ k ∈ Ico r N, Real.sqrt (∑ u, D k u ^ 2) := p18_sqrt_sum_sq_finset_sum _ D
      _ ≤ ∑ k ∈ Ico r N, (C9 / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i ∈ grp k, v i ^ 2) :=
          Finset.sum_le_sum hDk_l2
      _ = C9 * ∑ k ∈ Ico r N, (1 / Real.sqrt ((2 : ℝ) ^ k)) * Real.sqrt (∑ i ∈ grp k, v i ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hS0 : 0 ≤ ∑ u, SCCutsPre.flipDiff μ g u τ ^ 2 :=
    Finset.sum_nonneg fun u _ => sq_nonneg _
  rw [← Real.sq_sqrt hS0]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2

/-- Column sum bound on `grp r` from CUTS-PRE `P9ColStmt`. -/
private lemma p18_col_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kt : ℝ} {A : Finset V} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : BallRows V ι) (J : Finset ι) (hBOK : BallRowsOK G d Kt A m B J)
    {Ccol : ℝ}
    (Hcol : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (x : ι' → V), (∀ i, x i ∈ A) →
      (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) → ∀ R : ℕ, 1 ≤ R → ∀ y : V,
        ∑ i ∈ univ.filter (fun i => x i ∉ SCTransport.Hset G d Kt (1 / (R : ℝ)) A),
            ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (x i) y ≤ Ccol)
    (r : ℕ) (u : V) :
    ∑ i ∈ J.filter (fun i => Nat.log 2 (B.s i) = r),
        ∑ k ∈ range (2 * 2 ^ r + 1), Walks.greenLen G d k (B.x i) u ≤ Ccol := by
  set grp_r := J.filter (fun i => Nat.log 2 (B.s i) = r)
  set R : ℕ := 2 ^ r with hRdef
  have hcol_sub := Hcol (↥grp_r) (fun i => B.x i.1)
    (fun i => (hBOK.1 i.1 (Finset.mem_filter.1 i.2).1).2.1)
    (fun z => by
      have hinj : Function.Injective (Subtype.val : ↥grp_r → ι) := Subtype.val_injective
      have hsub : (univ.filter (fun i : ↥grp_r => B.x i.1 = z)).image Subtype.val ⊆
          J.filter (fun i => B.x i = z) := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨⟨j, hj⟩, hjf, rfl⟩ := hi
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hjf).2⟩
      calc (univ.filter (fun i : ↥grp_r => B.x i.1 = z)).card
          = ((univ.filter (fun i : ↥grp_r => B.x i.1 = z)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (J.filter (fun i => B.x i = z)).card := Finset.card_le_card hsub
        _ ≤ m := hBOK.2 z)
    R Nat.one_le_two_pow u
  have hfilt : (univ.filter (fun i : ↥grp_r =>
      B.x i.1 ∉ SCTransport.Hset G d Kt (1 / (R : ℝ)) A)) = univ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hiJ := (Finset.mem_filter.1 hi).1
    have hlog := (Finset.mem_filter.1 hi).2
    have hret := (hBOK.1 i hiJ).2.2.2.2
    unfold SCCutsPre.Retained SCCutsPre.dyScale at hret
    rwa [hlog, ← hRdef] at hret
  rw [hfilt] at hcol_sub
  have hattach : ∑ i ∈ grp_r, ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u =
      ∑ i : ↥grp_r, ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i.1) u := by
    rw [← Finset.sum_attach grp_r]; rfl
  rw [hattach]
  exact hcol_sub

set_option maxHeartbeats 500000 in
/-- Per-scale interpolation step: replacing `Y_R` by `M_R^0` at scale `r` costs at most the pin
error on `grp r` plus the dyadic Schur term over scales `k ≥ r`. -/
private lemma p18_step_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kt : ℝ} {A : Finset V} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : BallRows V ι) (J : Finset ι) (hBOK : BallRowsOK G d Kt A m B J) (v : ι → ℝ)
    {C10 C9 Ccol : ℝ} (hC10 : 0 ≤ C10) (hC9 : 0 ≤ C9) (hCcol : 0 ≤ Ccol)
    (H10 : ∀ (a x : V) (s : ℕ), G.Adj a x → 2 ≤ s → SCCutsPre.FullBall G d x s →
      ∀ (S : Finset V) (σ0 : V → Bool), 0 < pinMass (SCCutsPre.muC G d) S σ0 →
        ∀ g : (V → Bool) → ℝ,
          (SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
              (fun τ => SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ -
                SCCutsPre.condE (pinLaw (SCCutsPre.muC G d) S σ0) (SCLarge.sphere G x s)
                  (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) τ)) ^ 2 ≤
            C10 * (1 + (s : ℝ)) * ∑ u ∈ ballInt G x s, ((d : ℝ)⁻¹) ^ G.dist x u *
              SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
                (fun τ => SCCutsPre.flipDiff (pinLaw (SCCutsPre.muC G d) S σ0) g u τ ^ 2))
    (H9 : ∀ (R : ℕ), 1 ≤ R → ∀ (σ : V → Bool) (u : ι → ℝ) (w : V → ℝ),
      ∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), ∑ y,
          |u i| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| *
            |w y| ≤
        C9 / Real.sqrt R * Real.sqrt (∑ i ∈ J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R), u i ^ 2) *
          Real.sqrt (∑ y, w y ^ 2))
    (Hcol : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (x : ι' → V), (∀ i, x i ∈ A) →
      (∀ z, (univ.filter (fun i => x i = z)).card ≤ m) → ∀ R : ℕ, 1 ≤ R → ∀ y : V,
        ∑ i ∈ univ.filter (fun i => x i ∉ SCTransport.Hset G d Kt (1 / (R : ℝ)) A),
            ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (x i) y ≤ Ccol)
    {N r : ℕ} (hlog_lt : ∀ i ∈ J, Nat.log 2 (B.s i) < N) (hrN : r < N) :
    let μ := SCCutsPre.muC G d
    let grp : ℕ → Finset ι := fun k => J.filter (fun i => Nat.log 2 (B.s i) = k)
    let Y : ι → (V → Bool) → ℝ := fun i σ => SCCutsPre.Yrow μ (B.a i) (B.x i) σ
    let M : ι → (V → Bool) → ℝ := fun i σ => M0 G d (B.a i) (B.x i) (B.s i) σ
    let Φ : ℕ → (V → Bool) → ℝ := fun s σ =>
      (∑ k ∈ range s, ∑ i ∈ grp k, v i * Y i σ) + (∑ k ∈ Ico s N, ∑ i ∈ grp k, v i * M i σ)
    let H : V → ℝ := fun z => min 1
      ((∑ i ∈ J.filter (fun i => B.a i = z), |v i|) +
        (∑ i ∈ J.filter (fun i => B.x i = z), |v i|))
    let vnorm : ℕ → ℝ := fun k => Real.sqrt (∑ i ∈ grp k, v i ^ 2)
    SCPositive.logMGF μ (Φ r) - SCPositive.logMGF μ (Φ (r + 1)) ≤
      (∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i)) +
        (Real.sqrt (3 * C10 * Ccol) * C9) * ∑ k ∈ Ico r N,
          (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) := by
  intro μ grp Y M Φ H vnorm
  have hμ := p18_muC_nonneg G hd
  have hμ1 := p18_muC_sum_one G hd
  set R : ℕ := 2 ^ r with hRdef
  have hpart : ∀ f : ι → ℝ, ∑ k ∈ range N, ∑ i ∈ grp k, f i = ∑ i ∈ J, f i := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2 (hlog_lt i hi)) f
  let Δr : (V → Bool) → ℝ := fun σ => ∑ i ∈ grp r, v i * (M i σ - Y i σ)
  have hΦ_eq : Φ r = fun σ => Φ (r + 1) σ + Δr σ := by
    funext σ
    have h1 : ∑ k ∈ range (r + 1), ∑ i ∈ grp k, v i * Y i σ =
        (∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ) + ∑ i ∈ grp r, v i * Y i σ :=
      Finset.sum_range_succ _ r
    have h2 : ∑ k ∈ Ico r N, ∑ i ∈ grp k, v i * M i σ =
        (∑ i ∈ grp r, v i * M i σ) + ∑ k ∈ Ico (r + 1) N, ∑ i ∈ grp k, v i * M i σ := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hrN]
    have h3 : ∑ i ∈ grp r, v i * (M i σ - Y i σ) =
        (∑ i ∈ grp r, v i * M i σ) - ∑ i ∈ grp r, v i * Y i σ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Φ, Δr, h1, h2]
    linarith
  rw [hΦ_eq]
  unfold SCPositive.logMGF
  refine p18_logMGF_interp_le μ hμ hμ1 (Φ (r + 1)) Δr fun t ht => ?_
  -- Linear coefficients `a` and non-linear tail `g`
  let w : ι → ℝ := fun i =>
    if Nat.log 2 (B.s i) < r then v i
    else if Nat.log 2 (B.s i) = r then (1 - t) * v i
    else 0
  have hw_abs : ∀ i, |w i| ≤ |v i| := by
    intro i; dsimp only [w]
    split_ifs
    · exact le_rfl
    · rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
    · rw [abs_zero]; exact abs_nonneg _
  let c0 : ℝ := ∑ i ∈ J, w i * SCCutsPre.sRow μ (B.a i) (B.x i)
  let a : V → ℝ := fun z =>
    -(∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)) -
      (∑ i ∈ J.filter (fun i => B.x i = z), w i)
  let g : (V → Bool) → ℝ := fun σ =>
    (∑ k ∈ Ico (r + 1) N, ∑ i ∈ grp k, v i * M i σ) + t * ∑ i ∈ grp r, v i * M i σ
  have hH_ge : ∀ z, min 1 |a z| ≤ H z := by
    intro z
    refine min_le_min le_rfl ?_
    dsimp only [a]
    have h1 : |-(∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)) -
          (∑ i ∈ J.filter (fun i => B.x i = z), w i)| ≤
        |∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)| +
        |∑ i ∈ J.filter (fun i => B.x i = z), w i| := by
      rw [show -(∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)) -
            (∑ i ∈ J.filter (fun i => B.x i = z), w i) =
          -(∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i) +
            ∑ i ∈ J.filter (fun i => B.x i = z), w i) by ring, abs_neg]
      exact abs_add_le _ _
    refine h1.trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hiJ := (Finset.mem_filter.1 hi).1
      obtain ⟨hs0, hs1⟩ := p18_sRow_mem G hd (hBOK.1 i hiJ).1
      rw [abs_mul, abs_of_nonneg hs0]
      calc |w i| * SCCutsPre.sRow μ (B.a i) (B.x i) ≤ |w i| * 1 :=
            mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
        _ = |w i| := mul_one _
        _ ≤ |v i| := hw_abs i
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hw_abs i)
  have hLin : ∀ σ, (∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ) +
      (1 - t) * (∑ i ∈ grp r, v i * Y i σ) = c0 + ∑ z, a z * SCCutsPre.occB z σ := by
    intro σ
    have hsum_w : (∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ) +
        (1 - t) * (∑ i ∈ grp r, v i * Y i σ) = ∑ i ∈ J, w i * Y i σ := by
      rw [← hpart (fun i => w i * Y i σ)]
      have hsplit : range N = range r ∪ insert r (Ico (r + 1) N) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (range r) (insert r (Ico (r + 1) N)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_insert, Finset.mem_Ico] at hk2
        omega
      have hnotr : r ∉ Ico (r + 1) N := by simp
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotr]
      have hlt : ∑ k ∈ range r, ∑ i ∈ grp k, w i * Y i σ =
          ∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ :=
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => by
          have hki := (Finset.mem_filter.1 hi).2
          have hkr := Finset.mem_range.1 hk
          simp [w, hki, hkr]
      have heq : ∑ i ∈ grp r, w i * Y i σ = (1 - t) * ∑ i ∈ grp r, v i * Y i σ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by
          have hri := (Finset.mem_filter.1 hi).2
          simp [w, hri]; ring
      have hgt : ∑ k ∈ Ico (r + 1) N, ∑ i ∈ grp k, w i * Y i σ = 0 :=
        Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun i hi => by
          have hki := (Finset.mem_filter.1 hi).2
          have hkr := (Finset.mem_Ico.1 hk).1
          have h1 : ¬ Nat.log 2 (B.s i) < r := by omega
          have h2 : ¬ Nat.log 2 (B.s i) = r := by omega
          simp [w, h1, h2]
      rw [hlt, heq, hgt, add_zero]
    rw [hsum_w]
    have hfa : ∑ z : V, (∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)) *
          SCCutsPre.occB z σ =
        ∑ i ∈ J, w i * SCCutsPre.sRow μ (B.a i) (B.x i) * SCCutsPre.occB (B.a i) σ := by
      have e : ∀ z : V, (∑ i ∈ J.filter (fun i => B.a i = z), w i * SCCutsPre.sRow μ (B.a i) (B.x i)) *
            SCCutsPre.occB z σ =
          ∑ i ∈ J.filter (fun i => B.a i = z),
            w i * SCCutsPre.sRow μ (B.a i) (B.x i) * SCCutsPre.occB (B.a i) σ := fun z => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl (fun z _ => e z)]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hfx : ∑ z : V, (∑ i ∈ J.filter (fun i => B.x i = z), w i) * SCCutsPre.occB z σ =
        ∑ i ∈ J, w i * SCCutsPre.occB (B.x i) σ := by
      have e : ∀ z : V, (∑ i ∈ J.filter (fun i => B.x i = z), w i) * SCCutsPre.occB z σ =
          ∑ i ∈ J.filter (fun i => B.x i = z), w i * SCCutsPre.occB (B.x i) σ := fun z => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl (fun z _ => e z)]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hR : c0 + ∑ z, a z * SCCutsPre.occB z σ =
        c0 - (∑ z : V, (∑ i ∈ J.filter (fun i => B.a i = z),
            w i * SCCutsPre.sRow μ (B.a i) (B.x i)) * SCCutsPre.occB z σ) -
          (∑ z : V, (∑ i ∈ J.filter (fun i => B.x i = z), w i) * SCCutsPre.occB z σ) := by
      dsimp only [a]
      have : ∀ z : V, (-(∑ i ∈ J.filter (fun i => B.a i = z),
            w i * SCCutsPre.sRow μ (B.a i) (B.x i)) -
          (∑ i ∈ J.filter (fun i => B.x i = z), w i)) * SCCutsPre.occB z σ =
          -((∑ i ∈ J.filter (fun i => B.a i = z),
            w i * SCCutsPre.sRow μ (B.a i) (B.x i)) * SCCutsPre.occB z σ) -
          ((∑ i ∈ J.filter (fun i => B.x i = z), w i) * SCCutsPre.occB z σ) := fun z => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [hR, hfa, hfx]
    dsimp only [c0, Y, SCCutsPre.Yrow]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hF_eq : (fun σ => Φ (r + 1) σ + t * Δr σ) = fun σ => c0 + p18_linF a g σ := by
    funext σ
    have h1 : ∑ k ∈ range (r + 1), ∑ i ∈ grp k, v i * Y i σ =
        (∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ) + ∑ i ∈ grp r, v i * Y i σ :=
      Finset.sum_range_succ _ r
    have h2 : ∑ i ∈ grp r, v i * (M i σ - Y i σ) =
        (∑ i ∈ grp r, v i * M i σ) - ∑ i ∈ grp r, v i * Y i σ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hL := hLin σ
    simp only [Φ, Δr, g, p18_linF] at hL ⊢
    rw [h1, h2, ← add_assoc c0, ← hL]
    ring
  rw [hF_eq, p18_tilt_add_const]
  set ν : (V → Bool) → ℝ := SCProb.tilt μ (p18_linF a g) with hνdef
  set q : Finset V → ℝ := p18_pinMarg μ a g with hqdef
  have hZF : 0 < ∑ τ, μ τ * Real.exp (p18_linF a g τ) :=
    SCLarge.sum_mu_exp_pos hμ hμ1 (p18_linF a g)
  have hν0 : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZF.le
  have hν1 : ∑ σ, ν σ = 1 := by
    simp only [hνdef, SCProb.tilt]; rw [← Finset.sum_div, div_self hZF.ne']
  obtain ⟨hq0, hq1, hdis, hqzero⟩ := p18_disintegrate μ hμ hμ1 a g
  -- Split `E_ν[Δr] = T1 + T2` using `M0pin`
  set T1 : ℝ := ∑ σ, ∑ S, ν σ * p18_pinPi a σ S *
      ∑ i ∈ grp r, v i * (M i σ - M0pin G d (B.a i) (B.x i) (B.s i) S σ) with hT1
  set T2 : ℝ := ∑ σ, ∑ S, ν σ * p18_pinPi a σ S *
      ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ) with hT2
  have hsplit_T : ∑ σ, ν σ * Δr σ = T1 + T2 := by
    rw [hT1, hT2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ S, (ν σ * p18_pinPi a σ S *
          ∑ i ∈ grp r, v i * (M i σ - M0pin G d (B.a i) (B.x i) (B.s i) S σ) +
        ν σ * p18_pinPi a σ S *
          ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ)) =
        ∑ S, ν σ * p18_pinPi a σ S * Δr σ := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, p18_sum_pinPi_eq_one, mul_one]
  -- Bound `T1` by `Σ_{i ∈ grp r} |v_i| b_i^*`
  have hT1_le : T1 ≤ ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) := by
    have hσ : ∀ σ, ∑ S, ν σ * p18_pinPi a σ S *
          ∑ i ∈ grp r, v i * (M i σ - M0pin G d (B.a i) (B.x i) (B.s i) S σ) ≤
        ν σ * ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) := by
      intro σ
      rcases (hμ σ).eq_or_lt with hμ0 | hμpos
      · have hνσ : ν σ = 0 := by
          rw [hνdef, SCProb.tilt]
          change SCCutsPre.muC G d σ * _ / _ = 0
          rw [← hμ0, zero_mul, zero_div]
        simp [hνσ]
      · have hπ_law := p18_isPinLaw a H hH_ge σ
        calc ∑ S, ν σ * p18_pinPi a σ S *
              ∑ i ∈ grp r, v i * (M i σ - M0pin G d (B.a i) (B.x i) (B.s i) S σ)
            ≤ ∑ S, ν σ * p18_pinPi a σ S *
              ∑ i ∈ grp r, |v i| * |M i σ - M0pin G d (B.a i) (B.x i) (B.s i) S σ| := by
              refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (hν0 σ) (hπ_law.1 S))
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← abs_mul]; exact le_abs_self _
          _ = ν σ * ∑ i ∈ grp r, |v i| * pinErr G d (B.a i) (B.x i) (B.s i) σ (p18_pinPi a σ) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold pinErr
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun S _ => by ring
          _ ≤ ν σ * ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (hν0 σ)
              have hiJ := (Finset.mem_filter.1 hi).1
              exact mul_le_mul_of_nonneg_left
                (p18_pinErr_le_pinSup G hd (hBOK.1 i hiJ).1 (B.s i) hμpos hπ_law) (abs_nonneg _)
    calc T1 ≤ ∑ σ, ν σ * ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = (∑ σ, ν σ) * ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) :=
          (Finset.sum_mul ..).symm
      _ = _ := by rw [hν1, one_mul]
  -- Bound `T2` via disintegration, [H10-BALL], `p18_col_bound`, and `p18_grad_bound`
  set Bgrad : ℝ := C9 * ∑ k ∈ Ico r N, (1 / Real.sqrt ((2 : ℝ) ^ k)) * vnorm k with hBgrad
  have hBgrad0 : 0 ≤ Bgrad := mul_nonneg hC9 (Finset.sum_nonneg fun k _ => by positivity)
  have hgrad_le : ∀ τ : V → Bool, ∑ u, SCCutsPre.flipDiff μ g u τ ^ 2 ≤ Bgrad ^ 2 :=
    fun τ => p18_grad_bound G B J hBOK v hC9 H9 hrN ht τ
  have hcol_r : ∀ u : V, ∑ i ∈ grp r, ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u ≤ Ccol :=
    fun u => p18_col_bound G hdeg B J hBOK Hcol r u
  have hT2_le : T2 ≤ (Real.sqrt (3 * C10 * Ccol) * C9) * ∑ k ∈ Ico r N,
      (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) := by
    have hT2_rw : T2 = ∑ S, ∑ σ, ν σ * p18_pinPi a σ S *
        ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ) := by
      rw [hT2, Finset.sum_comm]
    rw [hT2_rw]
    have hperS : ∀ S,
        ∑ σ, ν σ * p18_pinPi a σ S *
          ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ) ≤
        q S * (Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad * vnorm r) := by
      intro S
      rcases (hq0 S).eq_or_lt with hqS0 | hqSpos
      · have hqS0' : q S = 0 := hqS0.symm
        have hzero : ∀ σ, ν σ * p18_pinPi a σ S = 0 := hqzero S hqS0'
        rw [hqS0', zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun σ _ => ?_)
        rw [hzero σ, zero_mul]
      · obtain ⟨hMpos, hdisS⟩ := hdis S hqSpos
        set μS := pinLaw μ S (p18_fav a) with hμS
        set νS := SCProb.tilt μS g with hνS
        have hμS0 : ∀ τ, 0 ≤ μS τ := fun τ => by
          unfold μS pinLaw; split_ifs
          · exact div_nonneg (hμ τ) hMpos.le
          · exact le_rfl
        have hμS1 : ∑ τ, μS τ = 1 := by
          unfold μS pinLaw
          have : (∑ τ, if (∀ z ∈ S, τ z = p18_fav a z) then μ τ / pinMass μ S (p18_fav a) else 0) =
              pinMass μ S (p18_fav a) / pinMass μ S (p18_fav a) := by
            unfold pinMass; rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
          rw [this, div_self hMpos.ne']
        have hZνS : 0 < ∑ τ, μS τ * Real.exp (g τ) := SCLarge.sum_mu_exp_pos hμS0 hμS1 g
        have hνS0 : ∀ τ, 0 ≤ νS τ := fun τ =>
          div_nonneg (mul_nonneg (hμS0 τ) (Real.exp_pos _).le) hZνS.le
        have hνS1 : ∑ τ, νS τ = 1 := by
          simp only [hνS, SCProb.tilt]; rw [← Finset.sum_div, div_self hZνS.ne']
        let Mpin : ι → (V → Bool) → ℝ := fun i τ =>
          SCCutsPre.condE μS (SCLarge.sphere G (B.x i) (B.s i)) (Y i) τ
        have hLHS : ∑ σ, ν σ * p18_pinPi a σ S *
              ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ) =
            q S * ∑ i ∈ grp r, v i * SCCutsPre.Ex νS (fun τ => Mpin i τ - Y i τ) := by
          have h1 : ∀ σ, ν σ * p18_pinPi a σ S *
                ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ) =
              q S * (νS σ * ∑ i ∈ grp r, v i * (Mpin i σ - Y i σ)) := by
            intro σ
            rw [hdisS σ]
            by_cases hagree : ∀ z ∈ S, σ z = p18_fav a z
            · rw [mul_assoc]
              congr 2
              refine Finset.sum_congr rfl fun i _ => ?_
              have hce := p18_condE_pinLaw (μ := μ) (B := SCLarge.sphere G (B.x i) (B.s i))
                hMpos hagree (Y i)
              unfold Mpin M0pin
              rw [hce]
            · have hμSσ : μS σ = 0 := by unfold μS pinLaw; rw [if_neg hagree]
              have hνSσ : νS σ = 0 := by simp [hνS, SCProb.tilt, hμSσ]
              simp [hνSσ]
          rw [Finset.sum_congr rfl (fun σ _ => h1 σ), ← Finset.mul_sum]
          refine congrArg₂ (fun x y : ℝ => x * y) rfl ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold SCCutsPre.Ex
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring
        rw [hLHS]
        refine mul_le_mul_of_nonneg_left ?_ (hq0 S)
        have hsum_sq : ∑ i ∈ grp r, (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2 ≤
            (3 * C10 * Ccol * (R : ℝ)) * Bgrad ^ 2 := by
          have hrow : ∀ i ∈ grp r,
              (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2 ≤
                3 * C10 * (R : ℝ) * ∑ u,
                  (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                    SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
            intro i hi
            have hiJ := (Finset.mem_filter.1 hi).1
            have hiR : R ≤ B.s i ∧ B.s i < 2 * R := by
              have h' : i ∈ J.filter (fun i => 2 ^ r ≤ B.s i ∧ B.s i < 2 * 2 ^ r) := by
                rw [← p18_grp_eq G B J hBOK r]; exact hi
              exact (Finset.mem_filter.1 h').2
            obtain ⟨hadj, -, hs2, hball, -⟩ := hBOK.1 i hiJ
            have h10i := H10 (B.a i) (B.x i) (B.s i) hadj hs2 hball S (p18_fav a) hMpos g
            have hs_le : 1 + (B.s i : ℝ) ≤ 3 * (R : ℝ) := by
              have : 1 + B.s i ≤ 3 * R := by omega
              exact_mod_cast this
            have hEx0 : ∀ u, 0 ≤ SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
              fun u => Finset.sum_nonneg fun τ _ => mul_nonneg (hνS0 τ) (sq_nonneg _)
            have hball_le : ∑ u ∈ ballInt G (B.x i) (B.s i),
                  ((d : ℝ)⁻¹) ^ G.dist (B.x i) u *
                    SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) ≤
                ∑ u, (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                  SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
              calc ∑ u ∈ ballInt G (B.x i) (B.s i),
                    ((d : ℝ)⁻¹) ^ G.dist (B.x i) u *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2)
                  ≤ ∑ u ∈ ballInt G (B.x i) (B.s i),
                    (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
                    Finset.sum_le_sum fun u hu =>
                      mul_le_mul_of_nonneg_right
                        (p18_ballInt_greenLen G (B.x i) u hu (by omega)) (hEx0 u)
                _ ≤ ∑ u, (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
                      mul_nonneg (Finset.sum_nonneg fun k _ => SCPos0.greenLen_nonneg G d k _ _)
                        (hEx0 u)
            have hsum0 : 0 ≤ ∑ u ∈ ballInt G (B.x i) (B.s i),
                ((d : ℝ)⁻¹) ^ G.dist (B.x i) u *
                  SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
              Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) (hEx0 u)
            calc (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2
                ≤ C10 * (1 + (B.s i : ℝ)) * ∑ u ∈ ballInt G (B.x i) (B.s i),
                    ((d : ℝ)⁻¹) ^ G.dist (B.x i) u *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := h10i
              _ ≤ (3 * C10 * (R : ℝ)) * ∑ u ∈ ballInt G (B.x i) (B.s i),
                    ((d : ℝ)⁻¹) ^ G.dist (B.x i) u *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
                  refine mul_le_mul_of_nonneg_right ?_ hsum0
                  have := mul_le_mul_of_nonneg_left hs_le hC10; linarith
              _ ≤ 3 * C10 * (R : ℝ) * ∑ u,
                    (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                      SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
                  mul_le_mul_of_nonneg_left hball_le (by positivity)
          have hEx_grad : ∑ u, SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) ≤
              Bgrad ^ 2 := by
            unfold SCCutsPre.Ex
            rw [Finset.sum_comm]
            calc ∑ τ, ∑ u, νS τ * SCCutsPre.flipDiff μS g u τ ^ 2
                = ∑ τ, νS τ * ∑ u, SCCutsPre.flipDiff μS g u τ ^ 2 :=
                  Finset.sum_congr rfl fun τ _ => (Finset.mul_sum ..).symm
              _ ≤ ∑ τ, νS τ * Bgrad ^ 2 := Finset.sum_le_sum fun τ _ => by
                  refine mul_le_mul_of_nonneg_left ?_ (hνS0 τ)
                  calc ∑ u, SCCutsPre.flipDiff μS g u τ ^ 2
                      ≤ ∑ u, SCCutsPre.flipDiff μ g u τ ^ 2 :=
                        Finset.sum_le_sum fun u _ => by
                          rw [← sq_abs (SCCutsPre.flipDiff μS g u τ),
                            ← sq_abs (SCCutsPre.flipDiff μ g u τ)]
                          exact pow_le_pow_left₀ (abs_nonneg _)
                            (p18_abs_flipDiff_pinLaw_le hMpos g u τ) 2
                    _ ≤ Bgrad ^ 2 := hgrad_le τ
              _ = Bgrad ^ 2 := by rw [← Finset.sum_mul, hνS1, one_mul]
          calc ∑ i ∈ grp r, (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2
              ≤ ∑ i ∈ grp r, 3 * C10 * (R : ℝ) * ∑ u,
                  (∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                    SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) :=
                Finset.sum_le_sum hrow
            _ = 3 * C10 * (R : ℝ) * ∑ u,
                  (∑ i ∈ grp r, ∑ k ∈ range (2 * R + 1), Walks.greenLen G d k (B.x i) u) *
                    SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                refine congrArg (fun z : ℝ => 3 * C10 * (R : ℝ) * z) ?_
                exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul ..).symm
            _ ≤ 3 * C10 * (R : ℝ) * ∑ u,
                  Ccol * SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
                exact mul_le_mul_of_nonneg_right (hcol_r u)
                  (Finset.sum_nonneg fun τ _ => mul_nonneg (hνS0 τ) (sq_nonneg _))
            _ = (3 * C10 * Ccol * (R : ℝ)) *
                  ∑ u, SCCutsPre.Ex νS (fun τ => SCCutsPre.flipDiff μS g u τ ^ 2) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (3 * C10 * Ccol * (R : ℝ)) * Bgrad ^ 2 :=
                mul_le_mul_of_nonneg_left hEx_grad (by positivity)
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (grp r)
          (fun i => |v i|) (fun i => |SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)|)
        simp only [sq_abs] at hcs
        have hsqrt : Real.sqrt (∑ i ∈ grp r, (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2) ≤
            Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad := by
          calc _ ≤ Real.sqrt ((3 * C10 * Ccol * (R : ℝ)) * Bgrad ^ 2) := Real.sqrt_le_sqrt hsum_sq
            _ = Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                  Real.sqrt_sq hBgrad0]
        calc ∑ i ∈ grp r, v i * SCCutsPre.Ex νS (fun τ => Mpin i τ - Y i τ)
            ≤ ∑ i ∈ grp r, |v i| * |SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hneg : SCCutsPre.Ex νS (fun τ => Mpin i τ - Y i τ) =
                  -SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ) := by
                unfold SCCutsPre.Ex
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun τ _ => by ring
              rw [hneg, ← abs_neg (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)), ← abs_mul]
              exact le_abs_self _
          _ ≤ vnorm r * Real.sqrt (∑ i ∈ grp r, (SCCutsPre.Ex νS (fun τ => Y i τ - Mpin i τ)) ^ 2) :=
              hcs
          _ ≤ vnorm r * (Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad) :=
              mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
          _ = Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad * vnorm r := by ring
    calc ∑ S, ∑ σ, ν σ * p18_pinPi a σ S *
            ∑ i ∈ grp r, v i * (M0pin G d (B.a i) (B.x i) (B.s i) S σ - Y i σ)
        ≤ ∑ S, q S * (Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad * vnorm r) :=
          Finset.sum_le_sum fun S _ => hperS S
      _ = (∑ S, q S) * (Real.sqrt (3 * C10 * Ccol) * Real.sqrt (R : ℝ) * Bgrad * vnorm r) :=
          (Finset.sum_mul ..).symm
      _ = (Real.sqrt (3 * C10 * Ccol) * C9) * ∑ k ∈ Ico r N,
            (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) := by
          rw [hq1, one_mul, hBgrad, hRdef]
          push_cast
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
  linarith [hsplit_T, hT1_le, hT2_le]

end p18_aux

/-! ### Main theorem: [P18] (`cuts.md:220–236`) -/

/-- **[P18]** (`P18Stmt`; `cuts.md:220–236`), proved from [P18-SCALAR], [P17], [H10-BALL],
[P9-BALL], and CUTS-PRE `P9ColStmt`. -/
theorem p18_proof {d : ℕ} (hd : 2 ≤ d) (hs : P18ScalarStmt d) (h17 : P17Stmt d)
    (h10 : H10BallStmt d) (h9 : P9BallStmt d) (hcol : SCCutsPre.P9ColStmt d) : P18Stmt d := by
  intro Kt m hKt
  have hKt0 : 0 < Kt := by linarith
  obtain ⟨Csc, hCsc, Hsc⟩ := hs Kt m hKt
  obtain ⟨C17, hC17, H17⟩ := h17 Kt m hKt
  obtain ⟨C10, hC10, H10⟩ := h10
  obtain ⟨C9, hC9, H9⟩ := h9 Kt m hKt0
  obtain ⟨Ccol, hCcol, Hcol⟩ := hcol Kt hKt0 2 m
  set Cschur : ℝ := Real.sqrt (3 * C10 * Ccol) * C9 with hCschur
  have hCschur0 : 0 ≤ Cschur := by positivity
  set C : ℝ := Csc + C17 / 2 + 1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ) + 4 * Cschur with hC
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ B J hBOK v
  classical
  set μ := SCCutsPre.muC G d
  have hΘ0 : 0 ≤ SCTransport.thetaDy G d Kt A := SCLarge.thetaDy_nonneg' G d Kt A
  have hv2_0 : 0 ≤ ∑ i ∈ J, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  let Y : ι → (V → Bool) → ℝ := fun i σ => SCCutsPre.Yrow μ (B.a i) (B.x i) σ
  let M : ι → (V → Bool) → ℝ := fun i σ => M0 G d (B.a i) (B.x i) (B.s i) σ
  set N : ℕ := J.sup (fun i => Nat.log 2 (B.s i)) + 1
  let grp : ℕ → Finset ι := fun k => J.filter (fun i => Nat.log 2 (B.s i) = k)
  have hlog_lt : ∀ i ∈ J, Nat.log 2 (B.s i) < N := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => Nat.log 2 (B.s i)) hi)
  have hpart : ∀ f : ι → ℝ, ∑ k ∈ range N, ∑ i ∈ grp k, f i = ∑ i ∈ J, f i := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2 (hlog_lt i hi)) f
  let H : V → ℝ := fun z => min 1
    ((∑ i ∈ J.filter (fun i => B.a i = z), |v i|) +
      (∑ i ∈ J.filter (fun i => B.x i = z), |v i|))
  obtain ⟨hHmem, hHsupp, hH_l2⟩ := p18_env_facts G hdeg B J hBOK v
  have h17_app : ∑ i ∈ J, pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2 ≤
      C17 * (SCTransport.thetaDy G d Kt A + ∑ z, H z ^ 2) :=
    H17 V G hdeg A ι B J
      (fun i hi => ⟨(hBOK.1 i hi).1, (hBOK.1 i hi).2.1, by linarith [(hBOK.1 i hi).2.2.1],
        (hBOK.1 i hi).2.2.2.1⟩)
      hBOK.2 H hHmem hHsupp
  let Φ : ℕ → (V → Bool) → ℝ := fun r σ =>
    (∑ k ∈ range r, ∑ i ∈ grp k, v i * Y i σ) + (∑ k ∈ Ico r N, ∑ i ∈ grp k, v i * M i σ)
  let vnorm : ℕ → ℝ := fun k => Real.sqrt (∑ i ∈ grp k, v i ^ 2)
  have hstep : ∀ r ∈ range N,
      SCPositive.logMGF μ (Φ r) - SCPositive.logMGF μ (Φ (r + 1)) ≤
        (∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i)) +
          Cschur * ∑ k ∈ Ico r N,
            (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) :=
    fun r hr => p18_step_bound G hd hdeg B J hBOK v hC10 hC9 hCcol (H10 V G hdeg)
      (H9 V G hdeg A ι B J hBOK) (fun ι' _ _ => Hcol V G hdeg A ι') hlog_lt (Finset.mem_range.1 hr)
  have htele : SCPositive.logMGF μ (Φ 0) - SCPositive.logMGF μ (Φ N) =
      ∑ r ∈ range N, (SCPositive.logMGF μ (Φ r) - SCPositive.logMGF μ (Φ (r + 1))) :=
    (Finset.sum_range_sub' (fun r => SCPositive.logMGF μ (Φ r)) N).symm
  have hΦ0 : Φ 0 = fun σ => ∑ i ∈ J, v i * M i σ := by
    funext σ
    simp only [Φ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.Ico_zero_eq_range]
    exact hpart (fun i => v i * M i σ)
  have hΦN : Φ N = fun σ => ∑ i ∈ J, v i * Y i σ := by
    funext σ
    simp only [Φ, Finset.Ico_self, Finset.sum_empty, add_zero]
    exact hpart (fun i => v i * Y i σ)
  have hbase : SCPositive.logMGF μ (Φ N) ≤
      Csc * (SCTransport.thetaDy G d Kt A + ∑ i ∈ J, v i ^ 2) := by
    rw [hΦN]
    exact Hsc V G hdeg A ι B.a B.x J
      (fun i hi => ⟨(hBOK.1 i hi).1, (hBOK.1 i hi).2.1⟩) hBOK.2 v
  have hpin_tot : ∑ r ∈ range N, ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) ≤
      (C17 / 2) * SCTransport.thetaDy G d Kt A +
        (1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ)) * ∑ i ∈ J, v i ^ 2 := by
    rw [hpart]
    have ham : ∑ i ∈ J, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i) ≤
        (1 / 2) * (∑ i ∈ J, v i ^ 2) +
          (1 / 2) * (∑ i ∈ J, pinSup G d H (B.a i) (B.x i) (B.s i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (|v i| - pinSup G d H (B.a i) (B.x i) (B.s i)), sq_abs (v i)]
    nlinarith [h17_app, hH_l2]
  have hschur_tot : ∑ r ∈ range N, Cschur * ∑ k ∈ Ico r N,
        (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) ≤
      4 * Cschur * ∑ i ∈ J, v i ^ 2 := by
    rw [← Finset.mul_sum]
    have hds := p18_dyadic_schur N vnorm (fun k => Real.sqrt_nonneg _)
    have hvsq : ∑ r ∈ range N, vnorm r ^ 2 = ∑ i ∈ J, v i ^ 2 := by
      calc ∑ r ∈ range N, vnorm r ^ 2
          = ∑ r ∈ range N, ∑ i ∈ grp r, v i ^ 2 :=
            Finset.sum_congr rfl fun r _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
        _ = ∑ i ∈ J, v i ^ 2 := hpart (fun i => v i ^ 2)
    rw [hvsq] at hds
    calc Cschur * ∑ r ∈ range N, ∑ k ∈ Ico r N,
            (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k)
        ≤ Cschur * (4 * ∑ i ∈ J, v i ^ 2) := mul_le_mul_of_nonneg_left hds hCschur0
      _ = 4 * Cschur * ∑ i ∈ J, v i ^ 2 := by ring
  have hsum_steps : SCPositive.logMGF μ (Φ 0) - SCPositive.logMGF μ (Φ N) ≤
      (C17 / 2) * SCTransport.thetaDy G d Kt A +
        (1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ) + 4 * Cschur) * ∑ i ∈ J, v i ^ 2 := by
    rw [htele]
    calc ∑ r ∈ range N, (SCPositive.logMGF μ (Φ r) - SCPositive.logMGF μ (Φ (r + 1)))
        ≤ ∑ r ∈ range N, ((∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i)) +
            Cschur * ∑ k ∈ Ico r N,
              (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k)) :=
          Finset.sum_le_sum hstep
      _ = (∑ r ∈ range N, ∑ i ∈ grp r, |v i| * pinSup G d H (B.a i) (B.x i) (B.s i)) +
            ∑ r ∈ range N, Cschur * ∑ k ∈ Ico r N,
              (Real.sqrt ((2 : ℝ) ^ r) / Real.sqrt ((2 : ℝ) ^ k)) * (vnorm r * vnorm k) :=
          Finset.sum_add_distrib
      _ ≤ _ := by linarith [hpin_tot, hschur_tot]
  rw [← hΦ0]
  set Θ := SCTransport.thetaDy G d Kt A
  set V2 := ∑ i ∈ J, v i ^ 2
  have hE1 : 0 ≤ (1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ) + 4 * Cschur) * Θ :=
    mul_nonneg (by positivity) hΘ0
  have hE2 : 0 ≤ (C17 / 2) * V2 := mul_nonneg (by positivity) hv2_0
  have hC_eq : C * (Θ + V2) =
      Csc * (Θ + V2) + ((C17 / 2) * Θ + (1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ) + 4 * Cschur) * V2) +
        ((1 / 2 + C17 * ((d : ℝ) + 2) * (m : ℝ) + 4 * Cschur) * Θ + (C17 / 2) * V2) := by
    rw [hC]; ring
  linarith [hbase, hsum_steps, hE1, hE2, hC_eq]

/-- The proof has exactly the frozen type of the node `N.p18`. -/
example {d : ℕ} (hd : 2 ≤ d) (hs : P18ScalarStmt d) (h17 : P17Stmt d)
    (h10 : H10BallStmt d) (h9 : P9BallStmt d) (hcol : SCCutsPre.P9ColStmt d) :
    P18Stmt d = type_of% (p18_proof hd hs h17 h10 h9 hcol) := rfl

end CritFPTAS.SCCutsSparse.N
