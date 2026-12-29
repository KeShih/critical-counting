import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b node `n14_prob` (`levels.md:209–213`)

Proves `N14ProbStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n14_prob_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.SCLevels

section Helpers

/-- Connected component is monotone in the ambient subset (`levels.md:211`). -/
private theorem compOf_subset_of_subset {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {I M : Finset Λ} (hIM : I ⊆ M) {α : Λ} (hα : α ∈ I) :
    compOf H I α ⊆ compOf H M α := by
  intro β hβ
  obtain ⟨hβI, hreach⟩ := (mem_compOf_iff hα).1 hβ
  rw [mem_compOf_iff (hIM hα)]
  refine ⟨hIM hβI, ?_⟩
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {u v : (I : Set Λ)}, (H.induce (I : Set Λ)).Walk u v →
      (H.induce (M : Set Λ)).Reachable ⟨u.1, hIM u.2⟩ ⟨v.1, hIM v.2⟩ from h p
  intro u v q
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    have hstep : (H.induce (M : Set Λ)).Adj ⟨x.1, hIM x.2⟩ ⟨y.1, hIM y.2⟩ := hxy
    exact hstep.reachable.trans ih

/-- Heat-bath residual has zero expectation against any function omitting coordinate `z`
(`levels.md:212`). -/
private theorem sum_mu_hbRes_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    (μ : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (z : V) (c : (V → Bool) → ℝ)
    (homit : ∀ σ, c (SCProb.flipAt σ z) = c σ) :
    ∑ σ, μ σ * (c σ * SCProb.hbRes μ z σ) = 0 := by
  set T : (V → Bool) → ℝ := fun σ => μ σ * (c σ * SCProb.hbRes μ z σ) with hTdef
  have hinv : Function.Involutive (fun σ : V → Bool => SCProb.flipAt σ z) :=
    fun σ => SCProb.flipAt_flipAt σ z
  have hsym : ∑ σ, T (SCProb.flipAt σ z) = ∑ σ, T σ :=
    Fintype.sum_equiv (hinv.toPerm _) _ _ (fun _ => rfl)
  have hpair : ∀ σ, T σ + T (SCProb.flipAt σ z) = 0 := by
    intro σ
    set σ1 := Function.update σ z true with hσ1
    set σ0 := Function.update σ z false with hσ0
    have hf1 : SCProb.flipAt σ1 z = σ0 := by simp [SCProb.flipAt, hσ1, hσ0, Function.update_idem]
    have hf0 : SCProb.flipAt σ0 z = σ1 := by simp [SCProb.flipAt, hσ1, hσ0, Function.update_idem]
    have hcc : c σ0 = c σ1 := by rw [← hf1]; exact homit σ1
    have hsum_eq : T σ + T (SCProb.flipAt σ z) = T σ1 + T σ0 := by
      cases hz : σ z
      · have h0 : σ = σ0 := by
          funext y; by_cases hy : y = z <;> simp [σ0, hy, hz]
        rw [h0, hf0, add_comm]
      · have h1 : σ = σ1 := by
          funext y; by_cases hy : y = z <;> simp [σ1, hy, hz]
        rw [h1, hf1]
    rw [hsum_eq]
    dsimp only [T]
    set p1 := μ σ1
    set p0 := μ σ0
    have hp1 : 0 ≤ p1 := hμ σ1
    have hp0 : 0 ≤ p0 := hμ σ0
    have hb1 : SCProb.hbRes μ z σ1 = 1 - p1 / (p1 + p0) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, p1, p0]
    have hb0 : SCProb.hbRes μ z σ0 = 0 - p1 / (p1 + p0) := by
      simp [SCProb.hbRes, hσ1, hσ0, Function.update_idem, p1, p0]
    rw [hb1, hb0, hcc]
    rcases (add_nonneg hp1 hp0).eq_or_lt with hzero | hpos
    · have h1 : p1 = 0 := by linarith
      have h0 : p0 = 0 := by linarith
      simp [h1, h0]
    · have hne : p1 + p0 ≠ 0 := hpos.ne'
      change p1 * (c σ1 * (1 - p1 / (p1 + p0))) + p0 * (c σ1 * (0 - p1 / (p1 + p0))) = 0
      field_simp
      ring
  have h2 : 2 * ∑ σ, T σ = 0 := by
    calc 2 * ∑ σ, T σ = ∑ σ, T σ + ∑ σ, T (SCProb.flipAt σ z) := by rw [hsym]; ring
      _ = ∑ σ, (T σ + T (SCProb.flipAt σ z)) := (sum_add_distrib).symm
      _ = ∑ _σ : V → Bool, (0 : ℝ) := sum_congr rfl fun σ _ => hpair σ
      _ = 0 := sum_const_zero
  linarith

/-- Mean bound from `(N7)` representation (`levels.md:212`). -/
private theorem abs_expect_le_of_n7 {V : Type} [Fintype V] [DecidableEq V]
    (μ : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (S ξ : (V → Bool) → ℝ) (c : V → (V → Bool) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrep : ∀ σ, 0 < μ σ → S σ = ∑ z, c z σ * SCProb.hbRes μ z σ + ξ σ)
    (homit : ∀ z σ, c z (SCProb.flipAt σ z) = c z σ)
    (hξ : ∀ σ, 0 < μ σ → |ξ σ| ≤ ε) :
    |SCPositive.expect μ S| ≤ ε := by
  unfold SCPositive.expect
  have heq : ∑ σ, μ σ * S σ = ∑ σ, μ σ * ((∑ z, c z σ * SCProb.hbRes μ z σ) + ξ σ) := by
    refine sum_congr rfl fun σ _ => ?_
    rcases (hμ σ).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [hrep σ hpos]
  have hsplit : ∑ σ, μ σ * ((∑ z, c z σ * SCProb.hbRes μ z σ) + ξ σ) =
      (∑ z, ∑ σ, μ σ * (c z σ * SCProb.hbRes μ z σ)) + ∑ σ, μ σ * ξ σ := by
    have h1 : ∀ σ, μ σ * ((∑ z, c z σ * SCProb.hbRes μ z σ) + ξ σ) =
        (∑ z, μ σ * (c z σ * SCProb.hbRes μ z σ)) + μ σ * ξ σ := fun σ => by
      rw [mul_add, mul_sum]
    rw [sum_congr rfl fun σ _ => h1 σ, sum_add_distrib, sum_comm]
  have hzero : ∑ z, ∑ σ, μ σ * (c z σ * SCProb.hbRes μ z σ) = 0 :=
    sum_eq_zero fun z _ => sum_mu_hbRes_eq_zero μ hμ z (c z) (homit z)
  rw [heq, hsplit, hzero, zero_add]
  calc |∑ σ, μ σ * ξ σ| ≤ ∑ σ, |μ σ * ξ σ| := abs_sum_le_sum_abs _ _
    _ = ∑ σ, μ σ * |ξ σ| := sum_congr rfl fun σ _ => by rw [abs_mul, abs_of_nonneg (hμ σ)]
    _ ≤ ∑ σ, μ σ * ε := by
        refine sum_le_sum fun σ _ => ?_
        rcases (hμ σ).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hξ σ hpos) (hμ σ)
    _ = ε := by rw [← sum_mul, hμ1, one_mul]

/-- Hölder `ℓ^{4/3}` interpolation `Σ h^{4/3} ≤ (Σ h²)^{1/3} (Σ h)^{2/3}` (`levels.md:211–212`). -/
private theorem sum_rpow_four_thirds_le {V : Type} [Fintype V] (h : V → ℝ) (hh : ∀ z, 0 ≤ h z) :
    ∑ z, h z ^ ((4 : ℝ) / 3) ≤
      (∑ z, h z ^ 2) ^ ((1 : ℝ) / 3) * (∑ z, h z) ^ ((2 : ℝ) / 3) := by
  have hpq : (3 : ℝ).HolderConjugate ((3 : ℝ) / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  let f : V → ℝ := fun z => h z ^ ((2 : ℝ) / 3)
  have hf0 : ∀ z ∈ (univ : Finset V), 0 ≤ f z := fun z _ => Real.rpow_nonneg (hh z) _
  have hprod : ∀ z ∈ (univ : Finset V), h z ^ ((4 : ℝ) / 3) = f z * f z := by
    intro z _
    dsimp only [f]
    rcases (hh z).eq_or_lt with hz | hz
    · rw [← hz, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    · rw [← Real.rpow_add hz]; norm_num
  have hf3 : ∀ z ∈ (univ : Finset V), f z ^ (3 : ℝ) = h z ^ 2 := by
    intro z _
    dsimp only [f]
    rw [← Real.rpow_mul (hh z)]
    norm_num
  have hf32 : ∀ z ∈ (univ : Finset V), f z ^ ((3 : ℝ) / 2) = h z := by
    intro z _
    dsimp only [f]
    rw [← Real.rpow_mul (hh z)]
    norm_num
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset V) hpq hf0 hf0
  calc ∑ z, h z ^ ((4 : ℝ) / 3) = ∑ z, f z * f z := sum_congr rfl hprod
    _ ≤ (∑ z, f z ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∑ z, f z ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) := hH
    _ = (∑ z, h z ^ 2) ^ ((1 : ℝ) / 3) * (∑ z, h z) ^ ((2 : ℝ) / 3) := by
        rw [sum_congr rfl hf3, sum_congr rfl hf32]
        norm_num

/-- `x * exp(-c * l) ≤ b` for all sufficiently large `l` (`c > 0`, `b > 0`). -/
private theorem exists_exp_decay_le {x c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → x * Real.exp (-c * l) ≤ b := by
  by_cases hx : x ≤ 0
  · exact ⟨0, fun l _ => (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans hb.le⟩
  · push Not at hx
    refine ⟨⌈Real.log (x / b) / c⌉₊, fun l hl => ?_⟩
    have hl' : Real.log (x / b) / c ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hl)
    have h1 : Real.log (x / b) ≤ c * (l : ℝ) := by
      rwa [div_le_iff₀ hc, mul_comm] at hl'
    have h2 : x / b ≤ Real.exp (c * l) := by
      calc x / b = Real.exp (Real.log (x / b)) := (Real.exp_log (div_pos hx hb)).symm
        _ ≤ Real.exp (c * l) := Real.exp_le_exp.2 h1
    have h3 : x ≤ b * Real.exp (c * l) := by
      have := (div_le_iff₀ hb).1 h2; linarith
    calc x * Real.exp (-c * l) ≤ (b * Real.exp (c * l)) * Real.exp (-c * l) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = b * Real.exp (c * l + -c * l) := by rw [mul_assoc, ← Real.exp_add]
      _ = b := by simp

/-- Positive probability expectation of an exponential is strictly positive. -/
private theorem sum_mu_exp_pos {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (F : (V → Bool) → ℝ) :
    0 < ∑ σ, μ σ * Real.exp (F σ) := by
  have h0 : ∀ σ ∈ (univ : Finset (V → Bool)), 0 ≤ μ σ * Real.exp (F σ) :=
    fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le
  rcases (sum_nonneg h0).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hz := (sum_eq_zero_iff_of_nonneg h0).1 hzero.symm
    have : ∑ σ, μ σ = 0 := sum_eq_zero fun σ hσ =>
      (mul_eq_zero.1 (hz σ hσ)).resolve_right (Real.exp_pos _).ne'
    linarith

/-- Positive critical hard-core weight implies positive normalized measure `muC`. -/
private theorem hcWeight_pos_imp_muC_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool)
    (hw : 0 < SCProb.hcWeight G (fun _ => lamc d) σ) : 0 < SCCutsPre.muC G d σ := by
  have hind : IsIndep G (SCProb.occSet σ) := by
    unfold SCProb.hcWeight at hw
    split_ifs at hw with h
    · exact h
    · exact absurd hw (lt_irrefl 0)
  exact (SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) σ).2 hind

end Helpers

/-- **Node 8 (`n14_prob`) proved** (`levels.md:209–213`): `(N14)` unretained-mark probability bound
via `N11TreeNormStmt.4`, Hölder `ℓ^{4/3}`, `(N7)` mean decay, and root `(F10)(II)`. -/
theorem n14_prob_proof {d : ℕ} (hd : 2 ≤ d) : N14ProbStmt d := by
  classical
  intro hTreeNorm P C2t hP hTree
  have hLpos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hct1 : 1 / 4 ≤ P.ct := hP.1
  have hct2 : P.ct ≤ 1 / 2 := hP.2.1
  have hct0 : 0 < P.ct := by linarith
  have hC0 : 0 ≤ P.C0 := hP.2.2.1
  have hC1 : 1 ≤ P.C1 := hP.2.2.2.1
  refine ⟨P.ct * Real.log d / 16, by positivity, fun δ hδ hδle => ?_⟩
  set ε : ℝ := P.ct * Real.log d / 32 with hεdef
  have hε : 0 < ε := by positivity
  set cT : ℝ := P.ct / 2 * Real.log d - 2 * ε with hcTdef
  set c' : ℝ := P.ct * Real.log d / 4 with hc'def
  set c'' : ℝ := P.ct * Real.log d / 8 with hc''def
  set c14 : ℝ := P.ct * Real.log d / 32 with hc14def
  have hc14 : 0 < c14 := by positivity
  obtain ⟨Ce, hCe, htr⟩ := hTree ε hε
  obtain ⟨Crow, Ccol, Cop, Cpc, hCrow, hCcol, hCop, hCpc, hnorm⟩ :=
    hTreeNorm P C2t hP Ce ε hCe hε
  obtain ⟨Cind, hCind, hind⟩ :=
    SCLevels.N.ind hd P.K C2t P.ct P.C0 P.C1 Ce hct0 hct2 hC0 hC1 hCe ε hε
  obtain ⟨Cnl, hCnl, hnl⟩ := SCPositive.pos_nl_stmt hd
  set Ch : ℝ := ((P.Mslab : ℝ) * Cpc ^ 2) ^ ((1 : ℝ) / 3) * Crow ^ ((2 : ℝ) / 3) with hChdef
  have hCh : 0 ≤ Ch := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hCrow _)
  set C1 : ℝ := Cnl * Ch with hC1def
  have hc1low : 0 < c1N9 d P.ct ε / 2 - δ := by
    unfold c1N9; rw [hεdef]; linarith
  obtain ⟨r1, hr1⟩ := exists_exp_decay_le (x := Real.sqrt Cind) (c := c1N9 d P.ct ε / 2 - δ)
    (b := 1 / 2) hc1low (by norm_num)
  obtain ⟨r2, hr2⟩ := exists_exp_decay_le (x := C1) (c := P.ct * Real.log d / 12)
    (b := 1) (by positivity) one_pos
  obtain ⟨r3, hr3⟩ := exists_exp_decay_le (x := 4) (c := c14) (b := 1) hc14 one_pos
  set r0 : ℕ := max 1 (max r1 (max r2 r3)) with hr0def
  refine ⟨r0, c14, le_max_left _ _, hc14, ?_⟩
  intro V _ _ G _ hdeg l hl Zc hZc Λ _ _ L hLok j I hIj
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hl_r1 : r1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hl_r2 : r2 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl
  have hl_r3 : r3 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl
  set μ := SCCutsPre.muC G d with hμdef
  set H := L.prox G P.K0 l with hHdef
  set mR := L.mR P.c0 l with hmRdef
  set a := Real.exp (-δ * l) with hadef
  have hμ0 : ∀ σ, 0 ≤ μ σ := SCLevels.muC_nonneg G hd
  have hμ1 : ∑ σ, μ σ = 1 := SCLevels.muC_sum G hd
  -- If any `α ∈ I` is short or has `|compOf H I α| ≥ mR α`, the event is empty
  by_cases hIok : ∀ α ∈ I, L.sh α = false ∧ (compOf H I α).card < mR α
  · -- Regular labels with all induced components `< m_R`: apply `N11TreeNormStmt.4` + `(F10)(II)`
    have hIunret : ∀ α ∈ I, L.lst α = j ∧ L.sh α = false ∧ (compOf H I α).card < mR α :=
      fun α hα => ⟨hIj α hα, (hIok α hα).1, (hIok α hα).2⟩
    -- Extract `(N7)/(N8)` representation per label
    have hrep : ∀ α : Λ, ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
        (∀ σ, 0 < μ σ →
          nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ =
            ∑ z, cz z σ * SCProb.hbRes μ z σ + ξ σ) ∧
        (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
        (∀ z σ, 0 < μ σ →
          |cz z σ| ≤ Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) ∧
        (∀ σ, 0 < μ σ → |ξ σ| ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) ∧
        (∀ z σ, 0 < μ σ → 0 < μ (SCProb.flipAt σ z) →
          |nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ -
              nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) (SCProb.flipAt σ z)| ≤
            Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) :=
      fun α => htr V G hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) l hl1 (hLok.2.2.2.1 α)
    choose cz ξ hrepr homit _ hξ hflip using hrep
    have hsgn : ∀ α : Λ, |L.sgn α| = 1 := fun α => by
      rcases hLok.1 α with h | h <;> simp [h]
    -- Norms of `B` and `hz z = ∑_{α ∈ I} Bm α z`
    set Bm : Λ → V → ℝ := fun α z =>
      Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z with hBmdef
    have hBm0 : ∀ α z, 0 ≤ Bm α z := fun α z =>
      mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (qW_nonneg _ _ _ _ _)
    obtain ⟨_, hrowB, _, _, _, hunret_op⟩ := hnorm V G hdeg l hl1 Zc hZc L hLok
    set hz : V → ℝ := fun z => ∑ α ∈ I, Bm α z with hhzdef
    have hhz0 : ∀ z, 0 ≤ hz z := fun z => sum_nonneg fun α _ => hBm0 α z
    have hhz_l1 : ∑ z, hz z ≤ Crow * Real.exp (2 * ε * l) * (I.card : ℝ) := by
      calc ∑ z, hz z = ∑ α ∈ I, ∑ z, Bm α z := by rw [hhzdef, sum_comm]
        _ ≤ ∑ _α ∈ I, (Crow * Real.exp (2 * ε * l)) := sum_le_sum fun α _ => hrowB α
        _ = Crow * Real.exp (2 * ε * l) * (I.card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
    have hhz_l2 : ∑ z, hz z ^ 2 ≤
        ((P.Mslab : ℝ) * Cpc ^ 2) * Real.exp (-2 * cT * l) * (I.card : ℝ) := by
      have hop := hunret_op j I hIunret (fun _ => 1)
      have hlhs : ∑ z, (∑ α ∈ I, (1 : ℝ) * Bm α z) ^ 2 = ∑ z, hz z ^ 2 :=
        sum_congr rfl fun z _ => by simp [hhzdef]
      have hrhs : ∑ _α ∈ I, (1 : ℝ) ^ 2 = (I.card : ℝ) := by simp
      rw [hlhs, hrhs] at hop
      refine hop.trans_eq ?_
      have hexp : Real.exp (-cT * l) ^ 2 = Real.exp (-2 * cT * l) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp]; ring
    have hhz_43 : ∑ z, hz z ^ ((4 : ℝ) / 3) ≤ Ch * Real.exp (-c' * l) * (I.card : ℝ) := by
      have hH := sum_rpow_four_thirds_le hz hhz0
      have h13 : (∑ z, hz z ^ 2) ^ ((1 : ℝ) / 3) ≤
          (((P.Mslab : ℝ) * Cpc ^ 2) * Real.exp (-2 * cT * l) * (I.card : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hhz_l2 (by norm_num)
      have h23 : (∑ z, hz z) ^ ((2 : ℝ) / 3) ≤
          (Crow * Real.exp (2 * ε * l) * (I.card : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ => hhz0 _) hhz_l1 (by norm_num)
      have hcard_rpow : (I.card : ℝ) ^ ((1 : ℝ) / 3) * (I.card : ℝ) ^ ((2 : ℝ) / 3) =
          (I.card : ℝ) := by
        by_cases hI0 : I.card = 0
        · simp [hI0]
        · have hpos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI0
          rw [← Real.rpow_add hpos]; norm_num
      have hexp_rpow :
          Real.exp (-2 * cT * l) ^ ((1 : ℝ) / 3) * Real.exp (2 * ε * l) ^ ((2 : ℝ) / 3) =
            Real.exp (-c' * l) := by
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1; rw [hcTdef, hc'def, hεdef]; ring
      calc ∑ z, hz z ^ ((4 : ℝ) / 3)
          ≤ (∑ z, hz z ^ 2) ^ ((1 : ℝ) / 3) * (∑ z, hz z) ^ ((2 : ℝ) / 3) := hH
        _ ≤ (((P.Mslab : ℝ) * Cpc ^ 2) * Real.exp (-2 * cT * l) * (I.card : ℝ)) ^ ((1 : ℝ) / 3) *
              (Crow * Real.exp (2 * ε * l) * (I.card : ℝ)) ^ ((2 : ℝ) / 3) :=
            mul_le_mul h13 h23 (Real.rpow_nonneg (sum_nonneg fun _ _ => hhz0 _) _)
              (Real.rpow_nonneg (by positivity) _)
        _ = ((((P.Mslab : ℝ) * Cpc ^ 2) ^ ((1 : ℝ) / 3) * Real.exp (-2 * cT * l) ^ ((1 : ℝ) / 3)) *
              (I.card : ℝ) ^ ((1 : ℝ) / 3)) *
            ((Crow ^ ((2 : ℝ) / 3) * Real.exp (2 * ε * l) ^ ((2 : ℝ) / 3)) *
              (I.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
              Real.mul_rpow (by positivity) (Real.exp_pos _).le,
              Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
              Real.mul_rpow hCrow (Real.exp_pos _).le]
        _ = Ch * (Real.exp (-2 * cT * l) ^ ((1 : ℝ) / 3) * Real.exp (2 * ε * l) ^ ((2 : ℝ) / 3)) *
              ((I.card : ℝ) ^ ((1 : ℝ) / 3) * (I.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [hChdef]; ring
        _ = Ch * Real.exp (-c' * l) * (I.card : ℝ) := by rw [hexp_rpow, hcard_rpow]
    -- Mean bound `|E_μ[L.S G α]| ≤ a / 2` per label via `(N7)` + `SCLevels.N.ind`
    have hmean : ∀ α : Λ, |SCPositive.expect μ (L.S G α)| ≤ a / 2 := by
      intro α
      have hxi0 : 0 ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α) :=
        mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (xiW_nonneg _ _)
      have hexp_le : |SCPositive.expect μ (L.S G α)| ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α) :=
        abs_expect_le_of_n7 μ hμ0 hμ1 (L.S G α) (fun σ => L.sgn α * ξ α σ)
          (fun z σ => L.sgn α * cz α z σ) (Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) hxi0
          (fun σ hσ => by
            show L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ = _
            rw [hrepr α σ hσ, mul_add, mul_sum]
            congr 1; exact sum_congr rfl fun z _ => by ring)
          (fun z σ => by rw [homit α z σ])
          (fun σ hσ => by rw [abs_mul, hsgn, one_mul]; exact hξ α σ hσ)
      have hi := hind V G hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) l hl1 (hLok.2.2.2.1 α)
      have hsq : (Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) ^ 2 ≤
          Cind * Real.exp (-c1N9 d P.ct ε * l) := by
        have h1 : 0 ≤ ∑ z, (Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) *
            (Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) :=
          sum_nonneg fun z _ => mul_nonneg (mul_nonneg (by positivity) (lW_nonneg _ _ _ _ _ _ _))
            (mul_nonneg (by positivity) (qW_nonneg _ _ _ _ _))
        linarith
      have hxi_dec : Ce * Real.exp (ε * l) * xiW d (L.T₁ α) ≤
          Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2) * l) := by
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hxi0, Real.sqrt_mul hCind] at hrt
        have hrexp : Real.sqrt (Real.exp (-c1N9 d P.ct ε * l)) =
            Real.exp (-(c1N9 d P.ct ε / 2) * l) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        rwa [hrexp] at hrt
      calc |SCPositive.expect μ (L.S G α)|
          ≤ Ce * Real.exp (ε * l) * xiW d (L.T₁ α) := hexp_le
        _ ≤ Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2) * l) := hxi_dec
        _ = (Real.sqrt Cind * Real.exp (-(c1N9 d P.ct ε / 2 - δ) * l)) * a := by
            rw [hadef, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2) * a := mul_le_mul_of_nonneg_right (hr1 l hl_r1) (Real.exp_pos _).le
        _ = a / 2 := by ring
    -- Apply `(F10)(II)` to each signed sum `B_A(σ) = θ * ∑_{α ∈ I} s_A(α) S_α(σ)`
    set θ : ℝ := Real.exp (c'' * l) with hθdef
    have hθ : 0 < θ := Real.exp_pos _
    let sgnA : Finset Λ → Λ → ℝ := fun A α => if α ∈ A then 1 else -1
    let FA : Finset Λ → (V → Bool) → ℝ := fun A σ => ∑ α ∈ I, sgnA A α * L.S G α σ
    let BA : Finset Λ → (V → Bool) → ℝ := fun A σ => θ * FA A σ
    have hsgnA_abs : ∀ A α, |sgnA A α| = 1 := fun A α => by
      dsimp only [sgnA]; split_ifs <;> norm_num
    have hmgf : ∀ A : Finset Λ,
        ∑ σ, μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A)) ≤ Real.exp (I.card : ℝ) := by
      intro A
      have hfb : SCPositive.IsFlipBound G (fun _ => lamc d) (BA A) (fun z => θ * hz z) := by
        intro σ z hw1 hw2
        have hm1 : 0 < μ σ := hcWeight_pos_imp_muC_pos G hd σ hw1
        have hm2 : 0 < μ (SCProb.flipAt σ z) :=
          hcWeight_pos_imp_muC_pos G hd (SCProb.flipAt σ z) hw2
        have hdiff : BA A σ - BA A (SCProb.flipAt σ z) =
            θ * ∑ α ∈ I, sgnA A α * (L.S G α σ - L.S G α (SCProb.flipAt σ z)) := by
          dsimp only [BA, FA]
          rw [← mul_sub, ← sum_sub_distrib]
          congr 1; exact sum_congr rfl fun α _ => by ring
        rw [hdiff, abs_mul, abs_of_pos hθ, hhzdef]
        refine mul_le_mul_of_nonneg_left ?_ hθ.le
        calc |∑ α ∈ I, sgnA A α * (L.S G α σ - L.S G α (SCProb.flipAt σ z))|
            ≤ ∑ α ∈ I, |sgnA A α * (L.S G α σ - L.S G α (SCProb.flipAt σ z))| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ α ∈ I, Bm α z := by
              refine sum_le_sum fun α _ => ?_
              rw [abs_mul, hsgnA_abs, one_mul]
              show |L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ -
                  L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) (SCProb.flipAt σ z)| ≤ Bm α z
              rw [← mul_sub, abs_mul, hsgn, one_mul]
              exact hflip α z σ hm1 hm2
      have hlog := hnl V G hdeg (fun _ => lamc d) (fun _ => ⟨(lamc_pos hd).le, le_rfl⟩)
        (BA A) (fun z => θ * hz z) (fun z => mul_nonneg hθ.le (hhz0 z)) hfb
      have hrpow_sum : ∑ z, (θ * hz z) ^ ((4 : ℝ) / 3) =
          Real.exp ((4 / 3 : ℝ) * c'' * l) * ∑ z, hz z ^ ((4 : ℝ) / 3) := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [Real.mul_rpow hθ.le (hhz0 z), hθdef, ← Real.exp_mul]
        congr 2; ring
      have hbd : Cnl * ∑ z, (θ * hz z) ^ ((4 : ℝ) / 3) ≤ (I.card : ℝ) := by
        rw [hrpow_sum]
        calc Cnl * (Real.exp ((4 / 3 : ℝ) * c'' * l) * ∑ z, hz z ^ ((4 : ℝ) / 3))
            ≤ Cnl * (Real.exp ((4 / 3 : ℝ) * c'' * l) * (Ch * Real.exp (-c' * l) * (I.card : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hhz_43 (Real.exp_pos _).le) hCnl
          _ = (C1 * Real.exp (-(P.ct * Real.log d / 12) * l)) * (I.card : ℝ) := by
              rw [hC1def]
              have hex : Real.exp ((4 / 3 : ℝ) * c'' * l) * Real.exp (-c' * l) =
                  Real.exp (-(P.ct * Real.log d / 12) * l) := by
                rw [← Real.exp_add]; congr 1; rw [hc''def, hc'def]; ring
              calc Cnl * (Real.exp ((4 / 3 : ℝ) * c'' * l) * (Ch * Real.exp (-c' * l) * (I.card : ℝ)))
                  = Cnl * Ch * (Real.exp ((4 / 3 : ℝ) * c'' * l) * Real.exp (-c' * l)) *
                      (I.card : ℝ) := by ring
                _ = (Cnl * Ch * Real.exp (-(P.ct * Real.log d / 12) * l)) * (I.card : ℝ) := by
                    rw [hex]
          _ ≤ 1 * (I.card : ℝ) := mul_le_mul_of_nonneg_right (hr2 l hl_r2) (Nat.cast_nonneg _)
          _ = (I.card : ℝ) := one_mul _
      have hlog' : Real.log (∑ σ, μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A))) ≤
          (I.card : ℝ) := hlog.trans hbd
      exact (Real.log_le_iff_le_exp
        (sum_mu_exp_pos hμ0 hμ1 (fun σ => BA A σ - SCPositive.expect μ (BA A)))).1 hlog'
    have hexp_FA : ∀ A : Finset Λ, SCPositive.expect μ (FA A) ≤ (a / 2) * (I.card : ℝ) := by
      intro A
      have hlin : SCPositive.expect μ (FA A) =
          ∑ α ∈ I, sgnA A α * SCPositive.expect μ (L.S G α) := by
        unfold SCPositive.expect
        dsimp only [FA]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun α _ => ?_
        exact sum_congr rfl fun σ _ => by ring
      rw [hlin]
      calc ∑ α ∈ I, sgnA A α * SCPositive.expect μ (L.S G α)
          ≤ ∑ α ∈ I, |sgnA A α * SCPositive.expect μ (L.S G α)| :=
            sum_le_sum fun α _ => le_abs_self _
        _ ≤ ∑ _α ∈ I, (a / 2) := by
            refine sum_le_sum fun α _ => ?_
            rw [abs_mul, hsgnA_abs, one_mul]; exact hmean α
        _ = (a / 2) * (I.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    -- Pointwise union bound over `I.powerset`
    have hpt : ∀ σ : V → Bool,
        ∏ α ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) α σ) ≤
          Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
            ∑ A ∈ I.powerset, Real.exp (BA A σ - SCPositive.expect μ (BA A)) := by
      intro σ
      by_cases hAll : ∀ α ∈ I, isUnretained H mR a (L.S G) α σ
      · have hlhs : ∏ α ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) α σ) = 1 :=
          prod_eq_one fun α hα => by unfold Probe3LEVELS.ind; rw [if_pos (hAll α hα)]
        rw [hlhs]
        let A0 : Finset Λ := I.filter (fun α => 0 ≤ L.S G α σ)
        have hA0 : A0 ∈ I.powerset := mem_powerset.2 (filter_subset _ _)
        have hFA0 : a * (I.card : ℝ) ≤ FA A0 σ := by
          have hterm : ∀ α ∈ I, a ≤ sgnA A0 α * L.S G α σ := fun α hα => by
            have hm : a < |L.S G α σ| := (hAll α hα).1
            dsimp only [sgnA, A0]
            by_cases h0 : 0 ≤ L.S G α σ
            · rw [if_pos (mem_filter.2 ⟨hα, h0⟩), one_mul]
              rw [abs_of_nonneg h0] at hm; exact hm.le
            · rw [if_neg (by simp [h0])]
              have hneg : L.S G α σ < 0 := lt_of_not_ge h0
              rw [abs_of_neg hneg] at hm; linarith
          calc a * (I.card : ℝ) = ∑ _α ∈ I, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ α ∈ I, sgnA A0 α * L.S G α σ := sum_le_sum hterm
        have hEBA0 : SCPositive.expect μ (BA A0) = θ * SCPositive.expect μ (FA A0) := by
          unfold SCPositive.expect; dsimp only [BA]; rw [mul_sum]
          exact sum_congr rfl fun τ _ => by ring
        have hdiff : θ * (a / 2) * (I.card : ℝ) ≤ BA A0 σ - SCPositive.expect μ (BA A0) := by
          rw [hEBA0]
          dsimp only [BA]
          have := hexp_FA A0
          nlinarith
        have hterm0 : Real.exp (θ * (a / 2) * (I.card : ℝ)) ≤
            ∑ A ∈ I.powerset, Real.exp (BA A σ - SCPositive.expect μ (BA A)) :=
          (Real.exp_le_exp.2 hdiff).trans
            (single_le_sum (f := fun A => Real.exp (BA A σ - SCPositive.expect μ (BA A)))
              (fun A _ => (Real.exp_pos _).le) hA0)
        calc (1 : ℝ) = Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
              Real.exp (θ * (a / 2) * (I.card : ℝ)) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
              ∑ A ∈ I.powerset, Real.exp (BA A σ - SCPositive.expect μ (BA A)) :=
            mul_le_mul_of_nonneg_left hterm0 (Real.exp_pos _).le
      · push Not at hAll
        obtain ⟨α, hαI, hnot⟩ := hAll
        have hlhs : ∏ β ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) β σ) = 0 :=
          prod_eq_zero hαI (by unfold Probe3LEVELS.ind; rw [if_neg hnot])
        rw [hlhs]
        exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    -- Integrate over `μ` and compare exponents
    have hexp_bound : Real.log 2 + 1 - θ * (a / 2) ≤ -Real.exp (c14 * l) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h4le : 4 ≤ Real.exp (c14 * l) := by
        have h3 := hr3 l hl_r3
        have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (c14 * l)).le
        rw [mul_assoc, ← Real.exp_add] at this
        have h0 : -c14 * (l : ℝ) + c14 * (l : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero, mul_one, one_mul] at this
        exact this
      have hθa : Real.exp (2 * c14 * l) ≤ θ * a := by
        rw [hθdef, hadef, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hrate : 2 * c14 ≤ c'' - δ := by rw [hc14def, hc''def]; linarith
        have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg l)
        linarith
      have hsq : Real.exp (2 * c14 * l) = Real.exp (c14 * l) * Real.exp (c14 * l) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4exp : 4 * Real.exp (c14 * l) ≤ θ * a := by
        rw [hsq] at hθa
        exact (mul_le_mul_of_nonneg_right h4le (Real.exp_pos _).le).trans hθa
      linarith
    calc ∑ σ, μ σ * ∏ α ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) α σ)
        ≤ ∑ σ, μ σ * (Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
            ∑ A ∈ I.powerset, Real.exp (BA A σ - SCPositive.expect μ (BA A))) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ0 σ)
      _ = Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
            ∑ A ∈ I.powerset, ∑ σ, μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A)) := by
          rw [mul_sum]
          calc ∑ σ, μ σ * (Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
                  ∑ A ∈ I.powerset, Real.exp (BA A σ - SCPositive.expect μ (BA A)))
              = ∑ σ, ∑ A ∈ I.powerset, Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
                  (μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A))) :=
                sum_congr rfl fun σ _ => by
                  rw [mul_sum, mul_sum]; exact sum_congr rfl fun A _ => by ring
            _ = ∑ A ∈ I.powerset, ∑ σ, Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
                  (μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A))) := sum_comm
            _ = ∑ A ∈ I.powerset, Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
                  ∑ σ, μ σ * Real.exp (BA A σ - SCPositive.expect μ (BA A)) :=
                sum_congr rfl fun A _ => (mul_sum _ _ _).symm
      _ ≤ Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
            ∑ _A ∈ I.powerset, Real.exp (I.card : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun A _ => hmgf A) (Real.exp_pos _).le
      _ = Real.exp (-(θ * (a / 2) * (I.card : ℝ))) *
            ((2 : ℝ) ^ I.card * Real.exp (I.card : ℝ)) := by
          rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = Real.exp ((Real.log 2 + 1 - θ * (a / 2)) * (I.card : ℝ)) := by
          have h2pow : (2 : ℝ) ^ I.card = Real.exp ((I.card : ℝ) * Real.log 2) := by
            conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_nat_mul]
          rw [h2pow, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-(Real.exp (c14 * l) * (I.card : ℝ))) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_right hexp_bound (Nat.cast_nonneg I.card)
          linarith
  · -- Impossible event: product vanishes for every `σ`
    have hzero : ∀ σ : V → Bool,
        ∏ α ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) α σ) = 0 := by
      intro σ
      by_cases hAll : ∀ α ∈ I, isUnretained H mR a (L.S G) α σ
      · exfalso
        push Not at hIok
        obtain ⟨α, hαI, hbad⟩ := hIok
        have hunret := hAll α hαI
        by_cases hsh : L.sh α = false
        · have hge : mR α ≤ (compOf H I α).card := hbad hsh
          have hsub : I ⊆ markedSet a (L.S G) σ := fun β hβ =>
            mem_filter.2 ⟨mem_univ _, (hAll β hβ).1⟩
          have hcard_le : (compOf H I α).card ≤ (compOf H (markedSet a (L.S G) σ) α).card :=
            card_le_card (compOf_subset_of_subset hsub hαI)
          have hlt := hunret.2
          omega
        · have htrue : L.sh α = true := Bool.eq_true_of_not_eq_false hsh
          have hmR1 : mR α = 1 := by
            rw [hmRdef]; unfold LabLevel.mR threshM; rw [htrue]; rfl
          have hαm : α ∈ markedSet a (L.S G) σ := mem_filter.2 ⟨mem_univ _, hunret.1⟩
          have hpos : 1 ≤ (compOf H (markedSet a (L.S G) σ) α).card :=
            card_pos.2 ⟨α, mem_compOf_self hαm⟩
          have hlt := hunret.2
          omega
      · push Not at hAll
        obtain ⟨α, hαI, hnot⟩ := hAll
        exact prod_eq_zero hαI (by unfold Probe3LEVELS.ind; rw [if_neg hnot])
    have hsum0 : ∑ σ, μ σ * ∏ α ∈ I, Probe3LEVELS.ind (isUnretained H mR a (L.S G) α σ) = 0 :=
      sum_eq_zero fun σ _ => by rw [hzero σ, mul_zero]
    rw [hsum0]
    exact (Real.exp_pos _).le

end CritFPTAS.SCLevelsN1518.N
