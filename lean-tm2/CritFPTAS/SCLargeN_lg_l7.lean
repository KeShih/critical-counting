import CritFPTAS.SCLargeDefs
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCTransportFinal

/-!
# SC-LARGE node [L7] `lg_l7` (large.md §4): proof of `LgL7Stmt`

Proves `theorem CritFPTAS.SCLarge.lg_l7_proof` with the verbatim frozen type of `lg_l7`
(`SCLargeNodes.lean:74-75`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

namespace LgL7Aux

/-! ## Section 1: Elementary helpers -/

lemma l7_lam_nonneg {V : Type*} {d : ℕ} {lamLo : ℝ} {lam : V → ℝ}
    (hlo : 0 < lamLo) (hlam : SCCutsPre.LamOK d lamLo lam) (v : V) : 0 ≤ lam v := by
  rcases hlam v with h0 | ⟨h1, -⟩
  · rw [h0]
  · linarith

lemma l7_isSubcrit {V : Type*} {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {lam : V → ℝ}
    (hlo : 0 < lamLo) (hlam : SCCutsPre.LamOK d lamLo lam) : IsSubcrit d lam := fun v => by
  rcases hlam v with h0 | ⟨h1, h2⟩
  · rw [h0]; exact ⟨le_rfl, (lamc_pos hd).le⟩
  · exact ⟨by linarith, h2⟩

lemma l7_phiA_mem {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ phiA α (d : ℝ)⁻¹ ∧ phiA α (d : ℝ)⁻¹ ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hu0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 hd0
  have hu1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have hden : 0 < 1 - (d : ℝ)⁻¹ + α * (d : ℝ)⁻¹ := by nlinarith
  unfold phiA
  exact ⟨div_nonneg (mul_nonneg hα0.le hu0.le) hden.le, (div_le_one hden).2 (by linarith)⟩

lemma l7_V0_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) :
    0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0 SCTransport.Sop
  refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) ?_))
  have h1 := SCPos0.posE_nonneg G d y
  have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

lemma l7_zL_bounds {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (K : ℝ)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) :
    0 ≤ SCTransport.thetaDy G d K (SCTransport.setA G P) ∧
      SCTransport.thetaDy G d K (SCTransport.setA G P) ≤ zL G d K h P ∧
      1 ≤ zL G d K h P := by
  obtain ⟨cN, CN, hcN, HN⟩ := SCPathCount.n1a hd
  have hpc : 1 ≤ SCPathCount.pcN1a d V G P := (HN V G hdeg).1 P
  have hth : 0 ≤ SCTransport.thetaDy G d K (SCTransport.setA G P) :=
    tsum_nonneg fun k => by positivity
  have hV0 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => l7_V0_nonneg G d hh v
  unfold zL
  exact ⟨hth, by linarith, by linarith⟩

lemma l7_greenLen_zero_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (z : V) : 1 ≤ greenLen G d 0 z z := by
  unfold greenLen
  have hmem : SimpleGraph.Path.nil ∈
      (univ : Finset (G.Path z z)).filter (fun p => p.1.length = 0) := by
    simp
  have h := Finset.single_le_sum (f := fun p : G.Path z z => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa using h

lemma l7_inv_pow_le_greenLen_of_pfrom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {z y : V} {p : List V}
    (hp : p ∈ pfrom G z) (hy : p.getLastD z = y) :
    ((d : ℝ)⁻¹) ^ (p.length - 1) ≤ greenLen G d (p.length - 1) z y := by
  obtain ⟨hhd, hnd, hch⟩ := mem_pfrom.1 hp
  have hne : p ≠ [] := ne_nil_of_head hhd
  have h1 : p.head hne = z := by
    rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
  have h2 : p.getLast hne = y := by
    rw [← hy, List.getLastD_eq_getLast?]; rw [List.getLast?_eq_some_getLast hne]; rfl
  let w : G.Walk z y := (SimpleGraph.Walk.ofSupport p hne hch).copy h1 h2
  have hw_supp : w.support = p := by
    simp [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
  have hw_path : w.IsPath := (SimpleGraph.Walk.isPath_def w).2 (by rw [hw_supp]; exact hnd)
  have hw_len : w.length = p.length - 1 := by
    have := SimpleGraph.Walk.length_support w
    rw [hw_supp] at this; omega
  let q : G.Path z y := ⟨w, hw_path⟩
  unfold greenLen
  have hmem : q ∈ (univ : Finset (G.Path z y)).filter (fun r => r.1.length = p.length - 1) :=
    mem_filter.2 ⟨mem_univ _, hw_len⟩
  have h := Finset.single_le_sum (f := fun r : G.Path z y => ((d : ℝ)⁻¹) ^ r.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa [q, hw_len] using h

lemma l7_rowsum_greenLen {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, greenLen G d l x y ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsym : ∑ y, greenLen G d l x y = ∑ y, greenLen G d l y x :=
    Finset.sum_congr rfl fun y _ => SCTransport.vb_greenLen_symm G d l x y
  rw [hsym]
  refine (SCTransport.sl1_colSum G (by omega) hdeg l x).trans ?_
  rw [div_le_iff₀ hd0]
  linarith

lemma l7_head_wt_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] {K C₂ c₀ Cq4 : ℝ} {B : ℕ} {h W : V → ℝ}
    {A : Finset V} {R : LgRows ι V} (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hCq4 : 0 ≤ Cq4)
    (hQ4 : LgQ4 G d K C₂ c₀ B h W A R)
    (hq4b : ∀ (k : ℕ) (z : V),
      SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z ≤
        Cq4 * K * (1 / 2 : ℝ) ^ k)
    (k : ℕ) (z : V) :
    ∑ i ∈ univ.filter (fun i => R.hd i = z ∧ R.sc i = k), R.wt i ≤
      ((d : ℝ) + 2) * C₂ * Cq4 * K * (1 / 2 : ℝ) ^ k := by
  set Nz : Finset V := insert z (G.neighborFinset z) with hNz
  have hmaps : ∀ i ∈ univ.filter (fun i => R.hd i = z ∧ R.sc i = k), R.org i ∈ Nz := by
    intro i hi
    have hhd : R.hd i = z := (mem_filter.1 hi).2.1
    rcases (hQ4.1 i).2 with heq | hadj
    · exact mem_insert.2 (Or.inl (hhd.symm.trans heq).symm)
    · rw [hhd] at hadj
      exact mem_insert.2 (Or.inr ((SimpleGraph.mem_neighborFinset G z _).2 hadj.symm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ u ∈ Nz,
      ∑ i ∈ (univ.filter (fun i => R.hd i = z ∧ R.sc i = k)).filter (fun i => R.org i = u),
        R.wt i ≤ C₂ * (Cq4 * K * (1 / 2 : ℝ) ^ k) := by
    intro u _
    have hsub : (univ.filter (fun i => R.hd i = z ∧ R.sc i = k)).filter (fun i => R.org i = u) ⊆
        univ.filter (fun i => R.org i = u ∧ R.sc i = k) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.2, hi.1.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hQ4.1 i).1).trans ?_
    exact (hQ4.2 k u).trans (mul_le_mul_of_nonneg_left (hq4b k u) hC₂)
  have hcard : (Nz.card : ℝ) ≤ (d : ℝ) + 2 := by
    have h1 : Nz.card ≤ 1 + (G.neighborFinset z).card := by
      rw [hNz]; have := Finset.card_insert_le z (G.neighborFinset z); omega
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := hdeg z
    exact_mod_cast (by omega : Nz.card ≤ d + 2)
  calc ∑ u ∈ Nz, ∑ i ∈ (univ.filter (fun i => R.hd i = z ∧ R.sc i = k)).filter
          (fun i => R.org i = u), R.wt i
      ≤ ∑ _u ∈ Nz, C₂ * (Cq4 * K * (1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hfib
    _ = (Nz.card : ℝ) * (C₂ * (Cq4 * K * (1 / 2 : ℝ) ^ k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 2) * (C₂ * (Cq4 * K * (1 / 2 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((d : ℝ) + 2) * C₂ * Cq4 * K * (1 / 2 : ℝ) ^ k := by ring

lemma l7_geom_sum_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) :
    ∑ k ∈ S, r ^ k ≤ 1 / (1 - r) := by
  set N := S.sup id + 1 with hN
  have hsub : S ⊆ range N := fun k hk =>
    mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _).trans ?_
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := by linarith
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

lemma l7_geom_sum_two_pow {M : ℝ} (hM : 0 ≤ M) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (2 : ℝ) ^ k ≤ M) : ∑ k ∈ S, (2 : ℝ) ^ k ≤ 2 * M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  · set km := S.max' hne
    have hsub : S ⊆ range (km + 1) := fun k hk =>
      mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    have h1 : ∑ k ∈ S, (2 : ℝ) ^ k ≤ ∑ k ∈ range (km + 1), (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
    have h2 : ∑ k ∈ range (km + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (km + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    have h3 : (2 : ℝ) ^ km ≤ M := hS km (Finset.max'_mem S hne)
    rw [pow_succ] at h2
    linarith

lemma l7_tilt_props {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (g : (V → Bool) → ℝ) :
    0 < ∑ σ, SCProb.hcMu G lam σ * Real.exp (g σ) ∧
      (∀ σ, 0 ≤ SCProb.tilt (SCProb.hcMu G lam) g σ) ∧
      ∑ σ, SCProb.tilt (SCProb.hcMu G lam) g σ = 1 ∧
      (∀ σ, SCProb.hcMu G lam σ = 0 → SCProb.tilt (SCProb.hcMu G lam) g σ = 0) ∧
      logMGF (SCProb.hcMu G lam) g =
        SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g) g -
          SCProb.kl (SCProb.tilt (SCProb.hcMu G lam) g) (SCProb.hcMu G lam) := by
  have hμ := hcMu_nonneg G hlam
  have hμ1 := hcMu_sum_one G hlam
  have hZ : 0 < ∑ σ, SCProb.hcMu G lam σ * Real.exp (g σ) := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, 0 < SCProb.hcMu G lam σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, SCProb.hcMu G lam σ = 0 :=
        Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (mem_univ σ₀))
  have hν0 : ∀ σ, 0 ≤ SCProb.tilt (SCProb.hcMu G lam) g σ := fun σ =>
    div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZ.le
  have hν1 : ∑ σ, SCProb.tilt (SCProb.hcMu G lam) g σ = 1 := by
    simp only [SCProb.tilt]; rw [← Finset.sum_div, div_self hZ.ne']
  have hac : ∀ σ, SCProb.hcMu G lam σ = 0 → SCProb.tilt (SCProb.hcMu G lam) g σ = 0 :=
    fun σ h => by simp [SCProb.tilt, h]
  have hkl := SCProb.kl_tilt_eq (SCProb.hcMu G lam) g hμ hZ
  refine ⟨hZ, hν0, hν1, hac, ?_⟩
  unfold logMGF SCPositive.expect
  linarith

/-! ## Section 2: Half (1) — bounding `∑ i ∈ J, w_i * (E_ν Y_i)^2` -/

lemma l7_mean_part {d : ℕ} (hd : 2 ≤ d)
    {lamLo κ Cbias : ℝ} (hlo : 0 < lamLo) (hκ : 0 < κ) (hCb : 0 ≤ Cbias)
    {Cs B Cov Nov m : ℕ} {K C₂ Ch c₀ CL2 CL4 Cq4 : ℝ}
    (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hCL2 : 0 ≤ CL2) (hCL4 : 0 ≤ CL4) (hCq4 : 0 ≤ Cq4)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h W : V → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ Ch)
    (P : List V) (lam : V → ℝ) (hlam : SCCutsPre.LamOK d lamLo lam)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (hH : LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD)
    {ω : ℝ} {k₀ : ℕ}
    (hL2_at : ∀ (a z : V), G.Adj a z →
      (lam z = lamc d ∨ (lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d)) →
      |expect (SCProb.hcMu G lam) (Yobs d lam a z)| ≤ CL2 * |dartOcc G d lam a z - (d : ℝ)⁻¹|)
    (hL4_at : ∀ k : ℕ, k₀ ≤ k →
      ((univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i)).card : ℝ) ≤
        CL4 * Real.exp (κ * 2 ^ k) * zL G d K h P)
    (hq4b : ∀ (k : ℕ) (z : V),
      SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k z ≤
        Cq4 * K * (1 / 2 : ℝ) ^ k) :
    ∑ i ∈ univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i ∧ 0 < R.wt i),
      R.wt i * expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i)) ^ 2 ≤
      (((d : ℝ) + 2) * C₂ * Cq4 * K * (CL2 * Cbias) ^ 2 * CL4 / (1 - Real.exp (-κ))) *
        zL G d K h P := by
  set J := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i ∧ 0 < R.wt i) with hJ
  set Cw : ℝ := ((d : ℝ) + 2) * C₂ * Cq4 * K with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  -- pointwise bound on each `i ∈ J`
  have hpt : ∀ i ∈ J, R.wt i * expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i)) ^ 2 ≤
      Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) := by
    intro i hi
    have hwi : 0 < R.wt i := (mem_filter.1 hi).2.2.2
    have hadj : G.Adj (R.tl i) (R.hd i) := (hH.2.1 i hwi).1
    have hcrit : CritBranch G d lamLo lam (R.tl i) (R.hd i) (sD (R.sc i)) := (hH.2.2.1 i hwi).1
    have hbias : BiasOK G d lam (R.tl i) (R.hd i) (2 ^ R.sc i / 4)
        (Cbias * Real.exp (-(κ * 2 ^ R.sc i))) := (hH.2.2.1 i hwi).2
    -- `[R.tl i, R.hd i] ∈ fwdPaths G (R.tl i) (R.hd i) 0`
    have hpath0 : [R.tl i, R.hd i] ∈ fwdPaths G (R.tl i) (R.hd i) 0 := by
      unfold fwdPaths
      rw [mem_filter]
      refine ⟨mem_pfrom.2 ⟨rfl, by simp [hadj.ne],
        List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩⟩, rfl, rfl⟩
    have hbd0 : |dartOcc G d lam (R.tl i) (R.hd i) - (d : ℝ)⁻¹| ≤
        Cbias * Real.exp (-(κ * 2 ^ R.sc i)) := by
      have := hbias 0 (Nat.zero_le _) [R.tl i, R.hd i] hpath0
      simpa using this
    have hEY : |expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i))| ≤
        CL2 * Cbias * Real.exp (-(κ * 2 ^ R.sc i)) := by
      calc |expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i))|
          ≤ CL2 * |dartOcc G d lam (R.tl i) (R.hd i) - (d : ℝ)⁻¹| :=
            hL2_at (R.tl i) (R.hd i) hadj hcrit.1
        _ ≤ CL2 * (Cbias * Real.exp (-(κ * 2 ^ R.sc i))) :=
            mul_le_mul_of_nonneg_left hbd0 hCL2
        _ = CL2 * Cbias * Real.exp (-(κ * 2 ^ R.sc i)) := by ring
    have hEY2 : expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i)) ^ 2 ≤
        (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) := by
      rw [← sq_abs]
      calc |expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i))| ^ 2
          ≤ (CL2 * Cbias * Real.exp (-(κ * 2 ^ R.sc i))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hEY 2
        _ = (CL2 * Cbias) ^ 2 * (Real.exp (-(κ * 2 ^ R.sc i))) ^ 2 := by ring
        _ = (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) := by
            rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hw_le : R.wt i ≤ Cw := by
      have h1 : R.wt i ≤ ∑ j ∈ univ.filter (fun j => R.hd j = R.hd i ∧ R.sc j = R.sc i), R.wt j :=
        Finset.single_le_sum (fun j _ => (hH.1.1 j).1) (mem_filter.2 ⟨mem_univ i, rfl, rfl⟩)
      have h2 := l7_head_wt_le G hdeg hC₂ hK.le hCq4 hH.1 hq4b (R.sc i) (R.hd i)
      have h3 : ((1 / 2 : ℝ) ^ R.sc i) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc R.wt i ≤ Cw * (1 / 2 : ℝ) ^ R.sc i := h1.trans (by simpa [hCw] using h2)
        _ ≤ Cw * 1 := mul_le_mul_of_nonneg_left h3 hCw0
        _ = Cw := mul_one _
    calc R.wt i * expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i)) ^ 2
        ≤ Cw * ((CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i))) :=
          mul_le_mul hw_le hEY2 (sq_nonneg _) hCw0
      _ = Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) := by ring
  -- group by scale `k = R.sc i`
  set S := J.image R.sc with hS
  have hmaps : ∀ i ∈ J, R.sc i ∈ S := fun i hi => mem_image_of_mem _ hi
  have hzL0 : 0 ≤ zL G d K h P := by
    have := (l7_zL_bounds hd G hdeg K (fun x => (hh x).1) P).2.2; linarith
  have hr0 : 0 ≤ Real.exp (-κ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - Real.exp (-κ) := by linarith
  calc ∑ i ∈ J, R.wt i * expect (SCProb.hcMu G lam) (Yobs d lam (R.tl i) (R.hd i)) ^ 2
      ≤ ∑ i ∈ J, Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) :=
        Finset.sum_le_sum hpt
    _ = ∑ k ∈ S, ∑ i ∈ J.filter (fun i => R.sc i = k),
          Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ R.sc i)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ S, ((J.filter (fun i => R.sc i = k)).card : ℝ) *
          (Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (CL4 * Real.exp (κ * 2 ^ k) * zL G d K h P) *
          (Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ k))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hk
        have hk₀ : k₀ ≤ R.sc i₀ := (mem_filter.1 hi₀).2.2.1
        have hsub : J.filter (fun i => R.sc i = R.sc i₀) ⊆
            univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = R.sc i₀ ∧ 0 < R.wt i) := by
          intro i hi
          simp only [hJ, mem_filter, mem_univ, true_and] at hi ⊢
          exact ⟨hi.1.1, hi.2, hi.1.2.2⟩
        have hcard : ((J.filter (fun i => R.sc i = R.sc i₀)).card : ℝ) ≤
            CL4 * Real.exp (κ * 2 ^ R.sc i₀) * zL G d K h P :=
          (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hL4_at (R.sc i₀) hk₀)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ∑ k ∈ S, (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) * Real.exp (-κ) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hexp : Real.exp (κ * (2 : ℝ) ^ k) * Real.exp (-(2 * κ * (2 : ℝ) ^ k)) =
            Real.exp (-(κ * (2 : ℝ) ^ k)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hkle : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        have hdec : Real.exp (-(κ * (2 : ℝ) ^ k)) ≤ Real.exp (-κ) ^ k := by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.2 (by nlinarith)
        calc (CL4 * Real.exp (κ * 2 ^ k) * zL G d K h P) *
              (Cw * (CL2 * Cbias) ^ 2 * Real.exp (-(2 * κ * (2 : ℝ) ^ k)))
            = (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) *
                (Real.exp (κ * 2 ^ k) * Real.exp (-(2 * κ * (2 : ℝ) ^ k))) := by ring
          _ = (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) * Real.exp (-(κ * (2 : ℝ) ^ k)) := by
              rw [hexp]
          _ ≤ (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) * Real.exp (-κ) ^ k :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) * ∑ k ∈ S, Real.exp (-κ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (Cw * (CL2 * Cbias) ^ 2 * CL4 * zL G d K h P) * (1 / (1 - Real.exp (-κ))) :=
        mul_le_mul_of_nonneg_left (l7_geom_sum_lt_one hr0 hr1 S) (by positivity)
    _ = (Cw * (CL2 * Cbias) ^ 2 * CL4 / (1 - Real.exp (-κ))) * zL G d K h P := by ring

lemma l7_pos_part {d : ℕ} (hd : 2 ≤ d)
    (hPot : PosPotStmt d) (hF6 : PosF6C2Stmt d)
    (K C₂ : ℝ) (B : ℕ) (hK : 0 < K) (hC₂ : 0 ≤ C₂) :
    ∃ Cpz Cpa : ℝ, 0 ≤ Cpz ∧ 0 ≤ Cpa ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (c₀ : ℝ) (h W : V → ℝ) (A : Finset V)
        (lam : V → ℝ), IsSubcrit d lam →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (J : Finset ι),
          LgQ4 G d K C₂ c₀ B h W A R →
          (∀ i ∈ J, G.Adj (R.tl i) (R.hd i) ∧
            0 ≤ phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ∧
            phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ≤ 1) →
          ∀ (ν : (V → Bool) → ℝ), (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCProb.hcMu G lam σ = 0 → ν σ = 0) →
            (∑ i ∈ J, R.wt i * expect ν (fun σ => centSpin G lam σ (R.hd i)) ^ 2 ≤
              Cpz * (SCTransport.thetaDy G d K A + SCProb.kl ν (SCProb.hcMu G lam))) ∧
            (∑ i ∈ J, R.wt i * (phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
                expect ν (fun σ => centSpin G lam σ (R.tl i))) ^ 2 ≤
              Cpa * (SCTransport.thetaDy G d K A + SCProb.kl ν (SCProb.hcMu G lam))) := by
  obtain ⟨CTz, hCTz, HFz⟩ := hF6 K C₂ 1 B hK hC₂ zero_le_one
  obtain ⟨CTa, hCTa, HFa⟩ := hF6 K C₂ (d : ℝ) B hK hC₂ (Nat.cast_nonneg d)
  obtain ⟨Cpz, hCpz, HPz⟩ := hPot CTz hCTz
  obtain ⟨Cpa, hCpa, HPa⟩ := hPot CTa hCTa
  refine ⟨Cpz, Cpa, hCpz, hCpa, fun V _ _ G _ hdeg c₀ h W A lam hsub ι _ _ R J hQ4 hJ ν hν0 hν1 hac => ?_⟩
  have hΘ0 : 0 ≤ SCTransport.thetaDy G d K A := tsum_nonneg fun k => by positivity
  set S : Finset ℕ := (univ : Finset ↥J).image (fun i => R.sc i.1) with hS
  have horg : ∀ (R' : PosRows ↥J V), (∀ i : ↥J, R'.org i = R.org i.1 ∧ R'.sc i = R.sc i.1 ∧ R'.wt i = R.wt i.1) →
      ∀ k ∈ S, ∀ z, orgScWt R' k z ≤
        C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z := by
    intro R' hR' k _ z
    unfold orgScWt
    have e1 : ∑ i ∈ univ.filter (fun i : ↥J => R'.org i = z ∧ R'.sc i = k), R'.wt i =
        ∑ i ∈ J.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have h1 := (mem_filter.1 hi).2
        rw [(hR' i).1, (hR' i).2.1] at h1
        exact mem_filter.2 ⟨i.2, h1⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        obtain ⟨hiJ, h1⟩ := mem_filter.1 hi
        refine ⟨⟨i, hiJ⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        rw [(hR' ⟨i, hiJ⟩).1, (hR' ⟨i, hiJ⟩).2.1]; exact h1
      · intro i _; exact (hR' i).2.2
    rw [e1]
    have hsubf : J.filter (fun i => R.org i = z ∧ R.sc i = k) ⊆
        univ.filter (fun i => R.org i = z ∧ R.sc i = k) :=
      fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubf fun i _ _ => (hQ4.1 i).1).trans (hQ4.2 k z)
  constructor
  · -- head spins `z_i`
    let Rz : PosRows ↥J V :=
      ⟨fun i => R.org i.1, fun i => R.hd i.1, fun _ => 0, fun i => R.wt i.1,
        fun i y => if y = R.hd i.1 then 1 else 0, fun i => R.sc i.1⟩
    have hker : RowsKernel G d 1 Rz := by
      intro i
      refine ⟨(hQ4.1 i.1).1, (hQ4.1 i.1).2, fun y => ?_⟩
      show |if y = R.hd i.1 then (1 : ℝ) else 0| ≤ 1 * greenLen G d 0 (R.hd i.1) y
      split_ifs with hy
      · subst hy; rw [abs_one, one_mul]; exact l7_greenLen_zero_self G d _
      · rw [abs_zero, one_mul]; exact SCPos0.greenLen_nonneg G d 0 _ _
    have hf6 := HFz V G hdeg c₀ h W A S ↥J Rz hker (fun i => mem_image_of_mem _ (mem_univ i))
      (horg Rz (fun _ => ⟨rfl, rfl, rfl⟩))
    obtain ⟨τ, -, -, -, -, -, Hpot⟩ := HPz V G hdeg _ hΘ0 ↥J Rz.mat hf6
    have hres := (Hpot lam hsub).2 ν hν0 hν1 hac
    have hrew : ∑ i : ↥J, rowExpect G ν lam Rz.mat i ^ 2 =
        ∑ i ∈ J, R.wt i * expect ν (fun σ => centSpin G lam σ (R.hd i)) ^ 2 := by
      rw [← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : rowExpect G ν lam Rz.mat i =
          Real.sqrt (R.wt i.1) * SCPositive.expect ν (fun σ => centSpin G lam σ (R.hd i.1)) := by
        unfold rowExpect SCPositive.expect rowX PosRows.mat
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hsum : ∑ y, (Real.sqrt (R.wt i.1) * (if y = R.hd i.1 then (1 : ℝ) else 0)) *
            centSpin G lam σ y = Real.sqrt (R.wt i.1) * centSpin G lam σ (R.hd i.1) := by
          simp [mul_ite]
        simp only [Rz]; rw [hsum]; ring
      rw [he, mul_pow, Real.sq_sqrt (hQ4.1 i.1).1]
    rwa [← hrew]
  · -- tail spins `a_i`
    let Ra : PosRows ↥J V :=
      ⟨fun i => R.org i.1, fun i => R.hd i.1, fun _ => 1, fun i => R.wt i.1,
        fun i y => if y = R.tl i.1 then phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ else 0,
        fun i => R.sc i.1⟩
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hker : RowsKernel G d (d : ℝ) Ra := by
      intro i
      obtain ⟨hadj, hc0, hc1⟩ := hJ i.1 i.2
      refine ⟨(hQ4.1 i.1).1, (hQ4.1 i.1).2, fun y => ?_⟩
      show |if y = R.tl i.1 then phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ else 0| ≤
        (d : ℝ) * greenLen G d 1 (R.hd i.1) y
      split_ifs with hy
      · subst hy
        rw [abs_of_nonneg hc0]
        have hg1 := SCTransport.vb_inv_le_greenLen_one G d hadj.symm
        calc phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ ≤ 1 := hc1
          _ = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd0.ne').symm
          _ ≤ (d : ℝ) * greenLen G d 1 (R.hd i.1) (R.tl i.1) :=
              mul_le_mul_of_nonneg_left hg1 hd0.le
      · rw [abs_zero]
        exact mul_nonneg hd0.le (SCPos0.greenLen_nonneg G d 1 _ _)
    have hf6 := HFa V G hdeg c₀ h W A S ↥J Ra hker (fun i => mem_image_of_mem _ (mem_univ i))
      (horg Ra (fun _ => ⟨rfl, rfl, rfl⟩))
    obtain ⟨τ, -, -, -, -, -, Hpot⟩ := HPa V G hdeg _ hΘ0 ↥J Ra.mat hf6
    have hres := (Hpot lam hsub).2 ν hν0 hν1 hac
    have hrew : ∑ i : ↥J, rowExpect G ν lam Ra.mat i ^ 2 =
        ∑ i ∈ J, R.wt i * (phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
          expect ν (fun σ => centSpin G lam σ (R.tl i))) ^ 2 := by
      rw [← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : rowExpect G ν lam Ra.mat i =
          Real.sqrt (R.wt i.1) * (phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ *
            SCPositive.expect ν (fun σ => centSpin G lam σ (R.tl i.1))) := by
        unfold rowExpect SCPositive.expect rowX PosRows.mat
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hsum : ∑ y, (Real.sqrt (R.wt i.1) *
              (if y = R.tl i.1 then phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ else 0)) *
            centSpin G lam σ y =
            Real.sqrt (R.wt i.1) * (phiA (lam (R.hd i.1) / lamc d) (d : ℝ)⁻¹ *
              centSpin G lam σ (R.tl i.1)) := by
          simp [mul_ite, mul_assoc]
        simp only [Ra]; rw [hsum]; ring
      rw [he, mul_pow, Real.sq_sqrt (hQ4.1 i.1).1]
    rwa [← hrew]

/-- Combining the mean and centred-spin bounds for `Y_i`. -/
lemma l7_Yobs_expect_decomp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (lam : V → ℝ) (a z : V) {ν : (V → Bool) → ℝ}
    (hν1 : ∑ σ, ν σ = 1) (hμ1 : ∑ σ, SCProb.hcMu G lam σ = 1) :
    SCPositive.expect ν (Yobs d lam a z) =
      SCPositive.expect (SCProb.hcMu G lam) (Yobs d lam a z) -
        phiA (lam z / lamc d) (d : ℝ)⁻¹ * SCPositive.expect ν (fun σ => centSpin G lam σ a) -
        SCPositive.expect ν (fun σ => centSpin G lam σ z) := by
  set c := phiA (lam z / lamc d) (d : ℝ)⁻¹ with hc
  have hY : ∀ (μ : (V → Bool) → ℝ), ∑ σ, μ σ = 1 →
      SCPositive.expect μ (Yobs d lam a z) =
        c * (1 - SCPositive.expect μ (fun σ => spinR σ a)) -
          SCPositive.expect μ (fun σ => spinR σ z) := fun μ hμ1 => by
    unfold SCPositive.expect Yobs
    rw [← hc]
    have e : ∑ σ, μ σ * (c * (1 - spinR σ a) - spinR σ z) =
        c * ∑ σ, μ σ - c * ∑ σ, μ σ * spinR σ a - ∑ σ, μ σ * spinR σ z := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e, hμ1]; ring
  have hC : ∀ x, SCPositive.expect ν (fun σ => centSpin G lam σ x) =
      SCPositive.expect ν (fun σ => spinR σ x) - hcMean G lam x := fun x => by
    unfold SCPositive.expect centSpin
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν1, one_mul]
  rw [hY ν hν1, hY (SCProb.hcMu G lam) hμ1, hC a, hC z]
  unfold hcMean
  ring

/-! ## Section 3: Tree-ball presentation (`pathWord`, `walkFrom`, `PinTree`, Markov factorization) -/

section TreeBall

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (d : ℕ) (σs : SlotLabel G d)

/-- Map a vertex list to its sequence of outgoing port labels. -/
def pathWord : List V → List (Fin (d + 1))
  | [] => []
  | [_] => []
  | u :: v :: rest => σs.slot u v :: pathWord (v :: rest)

/-- Follow a word of port labels from `z` via `σs.jmap`. -/
def walkFrom : V → List (Fin (d + 1)) → V
  | z, [] => z
  | z, i :: rest => walkFrom (σs.jmap (z, i)).1 rest

lemma pathWord_length : ∀ p : List V, (pathWord G d σs p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
      simp only [pathWord, List.length_cons]
      have ih := pathWord_length (v :: rest)
      simp only [List.length_cons] at ih
      omega

lemma pathWord_concat : ∀ (p : List V) (w : V) (hp : p ≠ []),
    pathWord G d σs (p ++ [w]) = pathWord G d σs p ++ [σs.slot (p.getLast hp) w]
  | [], _, hp => absurd rfl hp
  | [u], w, _ => by simp [pathWord]
  | u :: v :: rest, w, _ => by
      have ih := pathWord_concat (v :: rest) w (List.cons_ne_nil v rest)
      simpa [pathWord] using congrArg (fun l => σs.slot u v :: l) ih

lemma pathWord_dropLast : ∀ p : List V,
    (pathWord G d σs p).dropLast = pathWord G d σs p.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | u :: v :: w :: rest => by
      have ih := pathWord_dropLast (v :: w :: rest)
      have h1 : (σs.slot v w :: pathWord G d σs (w :: rest)) ≠ [] := List.cons_ne_nil _ _
      have h2 : (v :: w :: rest) ≠ [] := List.cons_ne_nil _ _
      have h3 : (w :: rest) ≠ [] := List.cons_ne_nil _ _
      calc (pathWord G d σs (u :: v :: w :: rest)).dropLast
          = σs.slot u v :: (pathWord G d σs (v :: w :: rest)).dropLast := by
            simp only [pathWord, List.dropLast_cons_of_ne_nil h1]
        _ = σs.slot u v :: pathWord G d σs (v :: w :: rest).dropLast := by rw [ih]
        _ = pathWord G d σs (u :: v :: w :: rest).dropLast := by
            simp only [List.dropLast_cons_of_ne_nil h2, List.dropLast_cons_of_ne_nil h3, pathWord]

lemma walkFrom_concat : ∀ (z : V) (γ : List (Fin (d + 1))) (i : Fin (d + 1)),
    walkFrom G d σs z (γ ++ [i]) = (σs.jmap (walkFrom G d σs z γ, i)).1
  | z, [], i => rfl
  | z, j :: rest, i => by
      simp only [List.cons_append, walkFrom]
      exact walkFrom_concat (σs.jmap (z, j)).1 rest i

lemma walkFrom_pathWord : ∀ (p : List V) (z : V),
    p.head? = some z → p.IsChain G.Adj →
    walkFrom G d σs z (pathWord G d σs p) = p.getLastD z
  | [], _, h, _ => by simp at h
  | [u], z, h, _ => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h; rfl
  | u :: v :: rest, z, h, hch => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      obtain ⟨huv, hch'⟩ := List.isChain_cons_cons.1 hch
      simp only [pathWord, walkFrom, σs.jmap_edge huv]
      rw [walkFrom_pathWord (v :: rest) v rfl hch']
      have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast hne]
      rfl

lemma pathWord_injOn_chain : ∀ (p₁ p₂ : List V) (z : V),
    p₁.head? = some z → p₁.IsChain G.Adj →
    p₂.head? = some z → p₂.IsChain G.Adj →
    pathWord G d σs p₁ = pathWord G d σs p₂ → p₁ = p₂
  | [], _, _, h1, _, _, _, _ => by simp at h1
  | _, [], _, _, _, h2, _, _ => by simp at h2
  | [u₁], [u₂], z, h1, _, h2, _, _ => by
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      rw [h1, h2]
  | [_], _ :: _ :: _, _, _, _, _, _, heq => by simp [pathWord] at heq
  | _ :: _ :: _, [_], _, _, _, _, _, heq => by simp [pathWord] at heq
  | u₁ :: v₁ :: r₁, u₂ :: v₂ :: r₂, z, h1, hch1, h2, hch2, heq => by
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      subst h1; subst h2
      obtain ⟨hv1, hr1⟩ := List.isChain_cons_cons.1 hch1
      obtain ⟨hv2, hr2⟩ := List.isChain_cons_cons.1 hch2
      simp only [pathWord, List.cons.injEq] at heq
      have hv : v₁ = v₂ := σs.inj hv1 hv2 heq.1
      subst hv
      congr 1
      exact pathWord_injOn_chain (v₁ :: r₁) (v₁ :: r₂) v₁ rfl hr1 rfl hr2 heq.2

/-- Interior simple paths from `z` of length `< s` (i.e. `≤ s` vertices) with nonzero activity. -/
def pGood (lam : V → ℝ) (z : V) (s : ℕ) : Finset (List V) :=
  (pfrom G z).filter (fun p => p.length ≤ s ∧ ∀ v ∈ p, lam v ≠ 0)

/-- Boundary simple paths from `z` of length `s` (`s + 1` vertices) whose parent path is in `pGood`. -/
def pBdry (lam : V → ℝ) (z : V) (s : ℕ) : Finset (List V) :=
  (pfrom G z).filter (fun p => p.length = s + 1 ∧ p.dropLast ∈ pGood G lam z s)

/-- The interior word set `S` of the ball. -/
def ballS (lam : V → ℝ) (z : V) (s : ℕ) : Finset (List (Fin (d + 1))) :=
  (pGood G lam z s).image (pathWord G d σs)

/-- The boundary word set `P` of the ball. -/
def ballP (lam : V → ℝ) (z : V) (s : ℕ) : Finset (List (Fin (d + 1))) :=
  (pBdry G lam z s).image (pathWord G d σs)

lemma pGood_prefix {lam : V → ℝ} {z : V} {s : ℕ} {p q : List V}
    (hp : p ∈ pGood G lam z s) (hq : q <+: p) (hqne : q ≠ []) :
    q ∈ pGood G lam z s := by
  obtain ⟨hpf, hlen, hnz⟩ := mem_filter.1 hp
  obtain ⟨hhd, hnd, hch⟩ := mem_pfrom.1 hpf
  obtain ⟨t, rfl⟩ := hq
  refine mem_filter.2 ⟨mem_pfrom.2 ⟨?_, (List.nodup_append.1 hnd).1, hch.prefix ⟨t, rfl⟩⟩,
    ?_, fun v hv => hnz v (List.mem_append_left t hv)⟩
  · rwa [List.head?_append_of_ne_nil _ hqne] at hhd
  · simp only [List.length_append] at hlen; omega

lemma ballS_len {lam : V → ℝ} {z : V} {s : ℕ} (hs : 1 ≤ s) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ ballS G d σs lam z s) : γ.length < s := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨hpf, hlen, -⟩ := mem_filter.1 hp
  have hne : p ≠ [] := ne_nil_of_head (mem_pfrom.1 hpf).1
  have hpos : 1 ≤ p.length := List.length_pos_iff.2 hne
  rw [pathWord_length]; omega

lemma ballP_len {lam : V → ℝ} {z : V} {s : ℕ} {γ : List (Fin (d + 1))}
    (hγ : γ ∈ ballP G d σs lam z s) : γ.length = s := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨-, hlen, -⟩ := mem_filter.1 hp
  rw [pathWord_length, hlen]; omega

lemma ball_lab_injOn {lam : V → ℝ} {z : V} {s : ℕ} (hball : SCCutsPre.FullBall G d z s) :
    Set.InjOn (walkFrom G d σs z)
      ((ballS G d σs lam z s ∪ ballP G d σs lam z s : Finset _) : Set _) := by
  have hfrom : ∀ γ ∈ ballS G d σs lam z s ∪ ballP G d σs lam z s,
      ∃ p ∈ pfrom G z, p.length ≤ s + 1 ∧ pathWord G d σs p = γ := by
    intro γ hγ
    rcases mem_union.1 hγ with hS | hP
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
      obtain ⟨hpf, hlen, -⟩ := mem_filter.1 hp
      exact ⟨p, hpf, by omega, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
      obtain ⟨hpf, hlen, -⟩ := mem_filter.1 hp
      exact ⟨p, hpf, by omega, rfl⟩
  intro γ₁ h₁ γ₂ h₂ heq
  obtain ⟨p₁, hp₁, hl₁, rfl⟩ := hfrom γ₁ h₁
  obtain ⟨p₂, hp₂, hl₂, rfl⟩ := hfrom γ₂ h₂
  have hw₁ := walkFrom_pathWord G d σs p₁ z (mem_pfrom.1 hp₁).1 (mem_pfrom.1 hp₁).2.2
  have hw₂ := walkFrom_pathWord G d σs p₂ z (mem_pfrom.1 hp₂).1 (mem_pfrom.1 hp₂).2.2
  have hpeq : p₁ = p₂ := hball.2 p₁ hp₁ p₂ hp₂ hl₁ hl₂ (by rw [← hw₁, ← hw₂, heq])
  rw [hpeq]

lemma ball_pinTree {lamLo : ℝ} {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {z : V} {s : ℕ} (hs : 1 ≤ s) (hz : lam z ≠ 0) :
    SCHeat.PinTree d lamLo (ballS G d σs lam z s) (ballP G d σs lam z s)
      (fun γ => lam (walkFrom G d σs z γ)) where
  root_mem := by
    refine mem_image.2 ⟨[z], mem_filter.2 ⟨mem_pfrom.2 ⟨rfl, List.nodup_singleton z,
      List.isChain_singleton z⟩, by simp [hs], by simpa using hz⟩, rfl⟩
  card_le := by simp
  disj := by
    rw [Finset.disjoint_left]
    intro γ hS hP
    have h1 := ballS_len G d σs hs hS
    have h2 := ballP_len G d σs hP
    omega
  pin_par γ hγ := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
    obtain ⟨hpf, hlen, hdl⟩ := mem_filter.1 hp
    refine ⟨?_, ?_⟩
    · intro h0
      have := pathWord_length G d σs p
      rw [h0, hlen] at this; simp at this; omega
    · rw [pathWord_dropLast]
      exact mem_image_of_mem _ hdl
  branch v hv := by
    set U := univ.filter (fun i : Fin (d + 1) =>
      v ++ [i] ∈ ballS G d σs lam z s ∪ ballP G d σs lam z s)
    by_cases hvS : v ∈ ballS G d σs lam z s
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hvS
      obtain ⟨hpf, -, -⟩ := mem_filter.1 hp
      obtain ⟨hhd, hnd, hch⟩ := mem_pfrom.1 hpf
      have hplen : 2 ≤ p.length := by
        have := pathWord_length G d σs p
        have hpos : 1 ≤ (pathWord G d σs p).length := List.length_pos_iff.2 hv
        omega
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdl_ne : p.dropLast ≠ [] := by
        intro h; have := List.length_dropLast (xs := p); rw [h] at this; simp at this; omega
      set u := p.getLast hpne
      set par := p.dropLast.getLast hdl_ne
      have hsplit : p.dropLast ++ [u] = p := List.dropLast_append_getLast hpne
      have hpar_adj : G.Adj par u := by
        have hch' : (p.dropLast ++ [u]).IsChain G.Adj := hsplit.symm ▸ hch
        have hrel := (List.isChain_append.1 hch').2.2
        exact hrel par (by rw [List.getLast?_eq_some_getLast hdl_ne]; rfl) u (by simp)
      set ipar : Fin (d + 1) := σs.slot u par
      have hnot : ipar ∉ U := by
        intro hmem
        have hmem' : pathWord G d σs p ++ [ipar] ∈ ballS G d σs lam z s ∪ ballP G d σs lam z s :=
          (mem_filter.1 hmem).2
        have hq_ex : ∃ q ∈ pfrom G z, pathWord G d σs q = pathWord G d σs p ++ [ipar] := by
          rcases mem_union.1 hmem' with hS | hP
          · obtain ⟨q, hq, hqe⟩ := mem_image.1 hS; exact ⟨q, (mem_filter.1 hq).1, hqe⟩
          · obtain ⟨q, hq, hqe⟩ := mem_image.1 hP; exact ⟨q, (mem_filter.1 hq).1, hqe⟩
        obtain ⟨q, hqf, hqe⟩ := hq_ex
        obtain ⟨qhd, qnd, qch⟩ := mem_pfrom.1 hqf
        have hqlen : 2 ≤ q.length := by
          have := pathWord_length G d σs q
          rw [hqe, List.length_append, List.length_singleton] at this
          have hpos : 1 ≤ (pathWord G d σs p).length := List.length_pos_iff.2 hv
          omega
        have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hqdl_ne : q.dropLast ≠ [] := by
          intro h; have := List.length_dropLast (xs := q); rw [h] at this; simp at this; omega
        have hqdl_pw : pathWord G d σs q.dropLast = pathWord G d σs p := by
          rw [← pathWord_dropLast, hqe, List.dropLast_concat]
        have hqdl_hd : q.dropLast.head? = some z := by
          have := List.dropLast_append_getLast hqne
          rw [← this, List.head?_append_of_ne_nil _ hqdl_ne] at qhd; exact qhd
        have hqdl_ch : q.dropLast.IsChain G.Adj := qch.prefix (List.dropLast_prefix q)
        have hqdl_eq : q.dropLast = p :=
          pathWord_injOn_chain G d σs q.dropLast p z hqdl_hd hqdl_ch hhd hch hqdl_pw
        set w := q.getLast hqne
        have hqsplit : p ++ [w] = q := by rw [← hqdl_eq]; exact List.dropLast_append_getLast hqne
        have huw : G.Adj u w := by
          have hch' : (p ++ [w]).IsChain G.Adj := hqsplit.symm ▸ qch
          exact (List.isChain_append.1 hch').2.2 u
            (by rw [List.getLast?_eq_some_getLast hpne]; rfl) w (by simp)
        have hslot : σs.slot u w = ipar := by
          rw [← hqsplit, pathWord_concat G d σs p w hpne] at hqe
          exact List.singleton_injective (List.append_cancel_left hqe)
        have hw_eq : w = par := σs.inj huw hpar_adj.symm hslot
        have hpar_mem : par ∈ p := by
          rw [← hsplit]; exact List.mem_append_left [u] (List.getLast_mem hdl_ne)
        have hnd' : (p ++ [w]).Nodup := hqsplit.symm ▸ qnd
        exact (List.nodup_append.1 hnd').2.2 par hpar_mem w (List.mem_singleton_self w) hw_eq.symm
      have hsub : U ⊆ univ.erase ipar := fun i hi =>
        mem_erase.2 ⟨fun h => hnot (h ▸ hi), mem_univ i⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_univ ipar), Finset.card_univ, Fintype.card_fin] at hc
      omega
    · have hU : U = ∅ := by
        ext i
        simp only [U, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hi
        rcases mem_union.1 hi with hS | hP
        · obtain ⟨q, hq, hqe⟩ := mem_image.1 hS
          have hqne : q.dropLast ≠ [] := by
            have := pathWord_length G d σs q
            rw [hqe, List.length_append, List.length_singleton] at this
            have hpos : 1 ≤ v.length := List.length_pos_iff.2 hv
            have hql : 2 ≤ q.length := by omega
            intro h; have := List.length_dropLast (xs := q); rw [h] at this; simp at this; omega
          have hdl : q.dropLast ∈ pGood G lam z s :=
            pGood_prefix G hq (List.dropLast_prefix q) hqne
          have hv' : v = pathWord G d σs q.dropLast := by
            rw [← pathWord_dropLast, hqe, List.dropLast_concat]
          exact hvS (hv' ▸ mem_image_of_mem _ hdl)
        · obtain ⟨q, hq, hqe⟩ := mem_image.1 hP
          have hdl := (mem_filter.1 hq).2.2
          have hv' : v = pathWord G d σs q.dropLast := by
            rw [← pathWord_dropLast, hqe, List.dropLast_concat]
          exact hvS (hv' ▸ mem_image_of_mem _ hdl)
      rw [hU]; simp
  lam_lo γ hγ := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
    obtain ⟨hpf, -, hnz⟩ := mem_filter.1 hp
    have hne : p ≠ [] := ne_nil_of_head (mem_pfrom.1 hpf).1
    rw [walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2]
    have hmem : p.getLastD z ∈ p := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      exact List.getLast_mem hne
    rcases hlam (p.getLastD z) with h0 | ⟨hlo, -⟩
    · exact absurd h0 (hnz _ hmem)
    · exact hlo
  lam_hi γ hγ := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
    obtain ⟨hpf, -, hnz⟩ := mem_filter.1 hp
    have hne : p ≠ [] := ne_nil_of_head (mem_pfrom.1 hpf).1
    rw [walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2]
    have hmem : p.getLastD z ∈ p := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      exact List.getLast_mem hne
    rcases hlam (p.getLastD z) with h0 | ⟨-, hhi⟩
    · exact absurd h0 (hnz _ hmem)
    · exact hhi

lemma ball_isBalanced {lam : V → ℝ} {z : V} {s : ℕ} :
    SCHeat.IsBalanced 1 (ballS G d σs lam z s) (ballP G d σs lam z s) := by
  intro v _ γ hγ γ' hγ' _ _
  rw [ballP_len G d σs hγ, ballP_len G d σs hγ', one_mul]

lemma ball_multBound {lam : V → ℝ} {z : V} {s : ℕ} (hball : SCCutsPre.FullBall G d z s) :
    SCHeat.MultBound 1 (ballP G d σs lam z s) (walkFrom G d σs z) := by
  intro y
  refine Finset.card_le_one.2 fun γ₁ h₁ γ₂ h₂ => ?_
  obtain ⟨h1P, hl1⟩ := mem_filter.1 h₁
  obtain ⟨h2P, hl2⟩ := mem_filter.1 h₂
  exact ball_lab_injOn G d σs hball (mem_union_right _ h1P) (mem_union_right _ h2P) (hl1.trans hl2.symm)

lemma ball_P_sub_sphere {lam : V → ℝ} {z : V} {s : ℕ} :
    (ballP G d σs lam z s).image (walkFrom G d σs z) ⊆ sphere G z s := by
  intro y hy
  obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hy
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨hpf, hlen, -⟩ := mem_filter.1 hp
  rw [walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2]
  exact mem_image.2 ⟨p, mem_filter.2 ⟨hpf, hlen⟩, rfl⟩

lemma ball_U_disj_sphere {lam : V → ℝ} {z : V} {s : ℕ} (hball : SCCutsPre.FullBall G d z s) :
    Disjoint ((ballS G d σs lam z s).image (walkFrom G d σs z)) (sphere G z s) := by
  rw [Finset.disjoint_left]
  intro y hyU hyS
  obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hyU
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨hpf, hplen, -⟩ := mem_filter.1 hp
  obtain ⟨q, hq, hqy⟩ := mem_image.1 hyS
  obtain ⟨hqf, hqlen⟩ := mem_filter.1 hq
  rw [walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2] at hqy
  have heq := hball.2 p hpf q hqf (by omega) (by omega) hqy.symm
  rw [heq] at hplen; omega

lemma ball_treeAdj_imp_GAdj {lam : V → ℝ} {z : V} {s : ℕ}
    {γ δ : List (Fin (d + 1))} (hγ : γ ∈ ballS G d σs lam z s) (hδ : δ ∈ ballS G d σs lam z s)
    (hadj : (SCHeat.treeG (Fin (d + 1))).Adj γ δ) :
    G.Adj (walkFrom G d σs z γ) (walkFrom G d σs z δ) := by
  have hstep : ∀ {α β : List (Fin (d + 1))} {i : Fin (d + 1)},
      α ∈ ballS G d σs lam z s → β ∈ ballS G d σs lam z s → β = α ++ [i] →
      G.Adj (walkFrom G d σs z α) (walkFrom G d σs z β) := by
    intro α β i hα hβ hba
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hα
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hβ
    obtain ⟨hpf, -, -⟩ := mem_filter.1 hp
    obtain ⟨hqf, -, -⟩ := mem_filter.1 hq
    obtain ⟨phd, -, pch⟩ := mem_pfrom.1 hpf
    obtain ⟨qhd, -, qch⟩ := mem_pfrom.1 hqf
    have hqlen : 2 ≤ q.length := by
      have := pathWord_length G d σs q
      rw [hba, List.length_append, List.length_singleton] at this
      have hp1 : 1 ≤ p.length := List.length_pos_iff.2 (ne_nil_of_head phd)
      have := pathWord_length G d σs p
      omega
    have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hqdl_ne : q.dropLast ≠ [] := by
      intro h; have := List.length_dropLast (xs := q); rw [h] at this; simp at this; omega
    have hqdl_pw : pathWord G d σs q.dropLast = pathWord G d σs p := by
      rw [← pathWord_dropLast, hba, List.dropLast_concat]
    have hqdl_hd : q.dropLast.head? = some z := by
      have := List.dropLast_append_getLast hqne
      rw [← this, List.head?_append_of_ne_nil _ hqdl_ne] at qhd; exact qhd
    have hqdl_eq : q.dropLast = p :=
      pathWord_injOn_chain G d σs q.dropLast p z hqdl_hd (qch.prefix (List.dropLast_prefix q))
        phd pch hqdl_pw
    have hpne : p ≠ [] := ne_nil_of_head phd
    have hsplit : p ++ [q.getLast hqne] = q := by
      rw [← hqdl_eq]; exact List.dropLast_append_getLast hqne
    have hrel := (List.isChain_append.1 (hsplit.symm ▸ qch)).2.2
    have h1 := hrel (p.getLast hpne) (by rw [List.getLast?_eq_some_getLast hpne]; rfl)
      (q.getLast hqne) (by simp)
    rw [walkFrom_pathWord G d σs p z phd pch, walkFrom_pathWord G d σs q z qhd qch,
      List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne,
      List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hqne]
    exact h1
  rcases hadj with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hstep hγ hδ hi
  · exact (hstep hδ hγ hi).symm

lemma ball_pin_adj {lam : V → ℝ} {z : V} {s : ℕ} (hs : 1 ≤ s)
    {δ : List (Fin (d + 1))} (hδ : δ ∈ ballP G d σs lam z s) :
    G.Adj (walkFrom G d σs z δ.dropLast) (walkFrom G d σs z δ) := by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hδ
  obtain ⟨hqf, hqlen, -⟩ := mem_filter.1 hq
  obtain ⟨qhd, -, qch⟩ := mem_pfrom.1 hqf
  have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hqdl_ne : q.dropLast ≠ [] := by
    intro h; have := List.length_dropLast (xs := q); rw [h] at this; simp at this; omega
  have hsplit : q.dropLast ++ [q.getLast hqne] = q := List.dropLast_append_getLast hqne
  have hqdl_hd : q.dropLast.head? = some z := by
    rw [← hsplit, List.head?_append_of_ne_nil _ hqdl_ne] at qhd; exact qhd
  have hrel := (List.isChain_append.1 (hsplit.symm ▸ qch)).2.2
  have h1 := hrel (q.dropLast.getLast hqdl_ne)
    (by rw [List.getLast?_eq_some_getLast hqdl_ne]; rfl) (q.getLast hqne) (by simp)
  rw [pathWord_dropLast,
    walkFrom_pathWord G d σs q.dropLast z hqdl_hd (qch.prefix (List.dropLast_prefix q)),
    walkFrom_pathWord G d σs q z qhd qch,
    List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hqdl_ne,
    List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hqne]
  exact h1

/-- Every `G`-neighbour of an interior vertex `lab γ` (`γ ∈ S`) is either a `treeG`-neighbour in `S`,
a boundary pin in `P` attached to `γ`, or an exterior vertex with activity `0`. -/
lemma ball_adj_char {lam : V → ℝ} {z : V} {s : ℕ} (hball : SCCutsPre.FullBall G d z s)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ ballS G d σs lam z s) {w : V}
    (hadj : G.Adj (walkFrom G d σs z γ) w) :
    (∃ δ ∈ ballS G d σs lam z s, (SCHeat.treeG (Fin (d + 1))).Adj γ δ ∧ walkFrom G d σs z δ = w) ∨
    (∃ δ ∈ ballP G d σs lam z s, δ.dropLast = γ ∧ walkFrom G d σs z δ = w) ∨
    (w ∉ (ballS G d σs lam z s).image (walkFrom G d σs z) ∧ lam w = 0) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨hpf, hplen, hnz⟩ := mem_filter.1 hp
  obtain ⟨phd, pnd, pch⟩ := mem_pfrom.1 hpf
  have hpne : p ≠ [] := ne_nil_of_head phd
  have hu_eq : walkFrom G d σs z (pathWord G d σs p) = p.getLast hpne := by
    rw [walkFrom_pathWord G d σs p z phd pch, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hpne]; rfl
  rw [hu_eq] at hadj
  set u := p.getLast hpne
  by_cases hwp : w ∈ p
  · -- `w ∈ p`: by `FullBall`, `w` must be the parent of `u` in `p`
    obtain ⟨A, B, hpAB⟩ := List.append_of_mem hwp
    have hBne : B ≠ [] := by
      rintro rfl
      have hwu : w = u := by
        have h1 := congrArg List.getLast? hpAB
        rw [List.getLast?_eq_some_getLast hpne, List.getLast?_concat] at h1
        exact (Option.some.inj h1).symm
      exact hadj.ne hwu.symm
    set q := A ++ [w, u]
    have hAw_pre : A ++ [w] <+: p := ⟨B, by rw [hpAB]; simp⟩
    have hAw_ne : A ++ [w] ≠ [] := by simp
    have hAw_hd : (A ++ [w]).head? = some z := by
      rw [hpAB, show A ++ w :: B = (A ++ [w]) ++ B by simp,
        List.head?_append_of_ne_nil _ hAw_ne] at phd
      exact phd
    have hAw_nd : (A ++ [w]).Nodup := by
      have h1 : ((A ++ [w]) ++ B).Nodup := by simpa [hpAB] using pnd
      exact (List.nodup_append.1 h1).1
    have hAw_ch : (A ++ [w]).IsChain G.Adj := pch.prefix hAw_pre
    have huB : u ∈ B := by
      have hu_last : u = B.getLast hBne := by
        have h1 := congrArg List.getLast? hpAB
        rw [List.getLast?_eq_some_getLast hpne,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w B),
          List.getLast?_cons_of_ne_nil hBne, List.getLast?_eq_some_getLast hBne] at h1
        exact Option.some.inj h1
      rw [hu_last]; exact List.getLast_mem hBne
    have hu_not : u ∉ A ++ [w] := by
      have h1 : ((A ++ [w]) ++ B).Nodup := by simpa [hpAB] using pnd
      intro hmem
      exact (List.nodup_append.1 h1).2.2 u hmem u huB rfl
    have hqf : q ∈ pfrom G z := by
      have hqeq : q = (A ++ [w]) ++ [u] := by simp [q]
      rw [hqeq]
      refine mem_pfrom.2 ⟨by rw [List.head?_append_of_ne_nil _ hAw_ne]; exact hAw_hd,
        List.nodup_append.2 ⟨hAw_nd, List.nodup_singleton u, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun h => hu_not (h ▸ ha)⟩,
        List.isChain_append.2 ⟨hAw_ch, List.isChain_singleton u, fun a ha b hb => by
          simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj.symm⟩⟩
    have hqlen : q.length ≤ s + 1 := by
      have h1 : p.length = A.length + 1 + B.length := by rw [hpAB]; simp; omega
      have h2 : 1 ≤ B.length := List.length_pos_iff.2 hBne
      simp only [q, List.length_append, List.length_cons, List.length_nil]
      omega
    have hqlast : q.getLastD z = p.getLastD z := by
      have hqeq : q = (A ++ [w]) ++ [u] := by simp [q]
      rw [hqeq, List.getLastD_concat, List.getLastD_eq_getLast?,
        List.getLast?_eq_some_getLast hpne]; rfl
    have hqp : q = p := hball.2 q hqf p hpf hqlen (by omega) hqlast
    left
    refine ⟨pathWord G d σs (A ++ [w]), mem_image_of_mem _ (pGood_prefix G hp hAw_pre hAw_ne), ?_, ?_⟩
    · right
      refine ⟨σs.slot w u, ?_⟩
      have hqeq : p = (A ++ [w]) ++ [u] := by rw [← hqp]; simp [q]
      rw [hqeq, pathWord_concat G d σs (A ++ [w]) u hAw_ne]
      have hlast : (A ++ [w]).getLast hAw_ne = w := List.getLast_concat
      rw [hlast]
    · rw [walkFrom_pathWord G d σs (A ++ [w]) z hAw_hd hAw_ch, List.getLastD_concat]
  · -- `w ∉ p`: extend `p` by `w`
    set q := p ++ [w]
    have hqf : q ∈ pfrom G z := mem_pfrom.2
      ⟨by rw [List.head?_append_of_ne_nil _ hpne]; exact phd,
       List.nodup_append.2 ⟨pnd, List.nodup_singleton w, fun a ha b hb => by
         rw [List.mem_singleton] at hb; subst hb; exact fun h => hwp (h ▸ ha)⟩,
       List.isChain_append.2 ⟨pch, List.isChain_singleton w, fun a ha b hb => by
         rw [List.getLast?_eq_some_getLast hpne] at ha
         simp only [Option.mem_def, Option.some.injEq] at ha
         simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
         subst ha; subst hb; exact hadj⟩⟩
    have hqpw : pathWord G d σs q = pathWord G d σs p ++ [σs.slot u w] :=
      pathWord_concat G d σs p w hpne
    have hqlab : walkFrom G d σs z (pathWord G d σs q) = w := by
      rw [walkFrom_pathWord G d σs q z (mem_pfrom.1 hqf).1 (mem_pfrom.1 hqf).2.2,
        List.getLastD_concat]
    rcases lt_or_eq_of_le hplen with hlt | heq
    · by_cases hlw : lam w = 0
      · right; right
        refine ⟨fun hmem => ?_, hlw⟩
        obtain ⟨δ, hδ, hδw⟩ := mem_image.1 hmem
        obtain ⟨r, hr, rfl⟩ := mem_image.1 hδ
        obtain ⟨hrf, -, hrnz⟩ := mem_filter.1 hr
        have hrne : r ≠ [] := ne_nil_of_head (mem_pfrom.1 hrf).1
        rw [walkFrom_pathWord G d σs r z (mem_pfrom.1 hrf).1 (mem_pfrom.1 hrf).2.2] at hδw
        have hmemr : w ∈ r := by
          rw [← hδw, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hrne]
          exact List.getLast_mem hrne
        exact hrnz w hmemr hlw
      · left
        have hqgood : q ∈ pGood G lam z s := mem_filter.2 ⟨hqf, by simp [q]; omega, fun v hv => by
          rcases List.mem_append.1 hv with hvp | hvw
          · exact hnz v hvp
          · rw [List.mem_singleton.1 hvw]; exact hlw⟩
        exact ⟨pathWord G d σs q, mem_image_of_mem _ hqgood, Or.inl ⟨σs.slot u w, hqpw⟩, hqlab⟩
    · right; left
      have hqbdry : q ∈ pBdry G lam z s := mem_filter.2
        ⟨hqf, by simp [q, heq], by simpa [q, List.dropLast_concat] using hp⟩
      exact ⟨pathWord G d σs q, mem_image_of_mem _ hqbdry, by rw [hqpw, List.dropLast_concat], hqlab⟩

/-- Combine an exterior configuration `ξ` (zero on `U = S.image lab`) with an interior word set `I`. -/
def combineCfg (S : Finset (List (Fin (d + 1)))) (lab : List (Fin (d + 1)) → V)
    (ξ : V → Bool) (I : Finset (List (Fin (d + 1)))) : V → Bool :=
  fun v => if v ∈ S.image lab then decide (v ∈ I.image lab) else ξ v

lemma combineCfg_of_mem {S I : Finset (List (Fin (d + 1)))} {lab : List (Fin (d + 1)) → V}
    (hinj : Set.InjOn lab (S : Set _)) (hI : I ⊆ S) (ξ : V → Bool)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ S) :
    combineCfg d S lab ξ I (lab γ) = decide (γ ∈ I) := by
  unfold combineCfg
  rw [if_pos (mem_image_of_mem lab hγ)]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · intro h
    obtain ⟨δ, hδI, hδeq⟩ := mem_image.1 h
    rwa [hinj (hI hδI) hγ hδeq] at hδI
  · intro h; exact mem_image_of_mem lab h

lemma combineCfg_of_notMem {S I : Finset (List (Fin (d + 1)))} {lab : List (Fin (d + 1)) → V}
    (ξ : V → Bool) {v : V} (hv : v ∉ S.image lab) :
    combineCfg d S lab ξ I v = ξ v := by
  unfold combineCfg; rw [if_neg hv]

lemma occSet_combineCfg {S I : Finset (List (Fin (d + 1)))} {lab : List (Fin (d + 1)) → V}
    (hI : I ⊆ S) {ξ : V → Bool} (hξ : ∀ v ∈ S.image lab, ξ v = false) :
    SCProb.occSet (combineCfg d S lab ξ I) = I.image lab ∪ SCProb.occSet ξ := by
  ext v
  simp only [SCProb.occSet, mem_filter, mem_univ, true_and, mem_union]
  by_cases hv : v ∈ S.image lab
  · rw [combineCfg, if_pos hv, decide_eq_true_eq, hξ v hv]
    simp
  · rw [combineCfg_of_notMem d ξ hv]
    have hnot : v ∉ I.image lab := fun h => hv (Finset.image_subset_image hI h)
    simp [hnot]

/-- Fundamental hard-core weight factorization across a full tree ball. -/
lemma hcWeight_combineCfg {lam : V → ℝ} {z : V} {s : ℕ} (hs : 1 ≤ s)
    (hball : SCCutsPre.FullBall G d z s)
    {ξ : V → Bool} (hξ : ∀ v ∈ (ballS G d σs lam z s).image (walkFrom G d σs z), ξ v = false)
    {I : Finset (List (Fin (d + 1)))} (hI : I ⊆ ballS G d σs lam z s) :
    SCProb.hcWeight G lam (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I) =
      SCProb.hcWeight G lam ξ *
        (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1)))
            (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)
         then ∏ γ ∈ I, lam (walkFrom G d σs z γ) else 0) := by
  set S := ballS G d σs lam z s
  set P := ballP G d σs lam z s
  set lab := walkFrom G d σs z
  set Sξ := SCHeat.pinS S P lab ξ
  have hinj : Set.InjOn lab (S : Set _) := fun a ha b hb h =>
    ball_lab_injOn G d σs hball (mem_union_left _ ha) (mem_union_left _ hb) h
  have hocc := occSet_combineCfg d hI hξ
  have hdisj : Disjoint (I.image lab) (SCProb.occSet ξ) := by
    rw [Finset.disjoint_left]
    intro v hvI hvξ
    have hvU : v ∈ S.image lab := Finset.image_subset_image hI hvI
    have := (mem_filter.1 hvξ).2
    rw [hξ v hvU] at this; exact Bool.false_ne_true this
  by_cases hWξ : SCProb.hcWeight G lam ξ = 0
  · rw [hWξ, zero_mul]
    unfold SCProb.hcWeight at hWξ ⊢
    rw [hocc]
    split_ifs at hWξ with hIξ
    · split_ifs with hIall
      · rw [Finset.prod_union hdisj, hWξ, mul_zero]
      · rfl
    · split_ifs with hIall
      · exfalso
        exact hIξ (fun a ha b hb => hIall a (mem_union_right _ ha) b (mem_union_right _ hb))
      · rfl
  · have hIξ : IsIndep G (SCProb.occSet ξ) := by
      by_contra hn; exact hWξ (by unfold SCProb.hcWeight; rw [if_neg hn])
    have hξnz : ∀ v ∈ SCProb.occSet ξ, lam v ≠ 0 := by
      intro v hv h0
      apply hWξ
      unfold SCProb.hcWeight; rw [if_pos hIξ]
      exact Finset.prod_eq_zero hv h0
    have hprod : ∏ v ∈ I.image lab ∪ SCProb.occSet ξ, lam v =
        (∏ v ∈ SCProb.occSet ξ, lam v) * ∏ γ ∈ I, lam (lab γ) := by
      rw [Finset.prod_union hdisj, mul_comm,
        Finset.prod_image (fun a ha b hb h => hinj (hI ha) (hI hb) h)]
    have hind_iff : IsIndep G (I.image lab ∪ SCProb.occSet ξ) ↔
        I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sξ := by
      rw [SCAn.Poisson.mem_indepSets_iff]
      constructor
      · intro hG
        refine ⟨?_, ?_⟩
        · intro γ hγI
          refine mem_filter.2 ⟨hI hγI, fun δ hδP hdl => ?_⟩
          by_contra htrue
          have hξδ : ξ (lab δ) = true := by cases h : ξ (lab δ) <;> simp_all
          have hmemξ : lab δ ∈ SCProb.occSet ξ := mem_filter.2 ⟨mem_univ _, hξδ⟩
          have hadj : G.Adj (lab γ) (lab δ) := by
            rw [← hdl]; exact ball_pin_adj G d σs hs hδP
          exact hG (lab γ) (mem_union_left _ (mem_image_of_mem lab hγI))
            (lab δ) (mem_union_right _ hmemξ) hadj
        · intro γ hγI δ hδI hadj
          exact hG (lab γ) (mem_union_left _ (mem_image_of_mem lab hγI))
            (lab δ) (mem_union_left _ (mem_image_of_mem lab hδI))
            (ball_treeAdj_imp_GAdj G d σs (hI hγI) (hI hδI) hadj)
      · rintro ⟨hISξ, hTind⟩ a ha b hb hadj
        rcases mem_union.1 ha with haI | haξ <;> rcases mem_union.1 hb with hbI | hbξ
        · obtain ⟨γ, hγI, rfl⟩ := mem_image.1 haI
          obtain ⟨δ, hδI, rfl⟩ := mem_image.1 hbI
          rcases ball_adj_char G d σs hball (hI hγI) hadj with
            ⟨δ', hδ'S, htadj, hlab⟩ | ⟨δ', hδ'P, -, hlab⟩ | ⟨hnot, -⟩
          · have hδeq : δ = δ' := hinj (hI hδI) hδ'S hlab.symm
            exact hTind γ hγI δ hδI (hδeq ▸ htadj)
          · have hδeq : δ = δ' :=
              ball_lab_injOn G d σs hball (mem_union_left _ (hI hδI))
                (mem_union_right _ hδ'P) hlab.symm
            have h1 := ballS_len G d σs hs (hI hδI)
            have h2 := ballP_len G d σs (hδeq ▸ hδ'P)
            omega
          · exact hnot (mem_image_of_mem lab (hI hδI))
        · obtain ⟨γ, hγI, rfl⟩ := mem_image.1 haI
          rcases ball_adj_char G d σs hball (hI hγI) hadj with
            ⟨δ', hδ'S, -, hlab⟩ | ⟨δ', hδ'P, hdl, hlab⟩ | ⟨-, h0⟩
          · have : ξ b = true := (mem_filter.1 hbξ).2
            rw [hξ b (hlab ▸ mem_image_of_mem lab hδ'S)] at this
            exact Bool.false_ne_true this
          · have hfalse := (mem_filter.1 (hISξ hγI)).2 δ' hδ'P hdl
            have htrue : ξ (lab δ') = true := by rw [show lab δ' = b from hlab]; exact (mem_filter.1 hbξ).2
            rw [hfalse] at htrue; exact Bool.false_ne_true htrue
          · exact hξnz b hbξ h0
        · obtain ⟨δ, hδI, rfl⟩ := mem_image.1 hbI
          rcases ball_adj_char G d σs hball (hI hδI) hadj.symm with
            ⟨γ', hγ'S, -, hlab⟩ | ⟨γ', hγ'P, hdl, hlab⟩ | ⟨-, h0⟩
          · have : ξ a = true := (mem_filter.1 haξ).2
            rw [hξ a (hlab ▸ mem_image_of_mem lab hγ'S)] at this
            exact Bool.false_ne_true this
          · have hfalse := (mem_filter.1 (hISξ hδI)).2 γ' hγ'P hdl
            have htrue : ξ (lab γ') = true := by rw [show lab γ' = a from hlab]; exact (mem_filter.1 haξ).2
            rw [hfalse] at htrue; exact Bool.false_ne_true htrue
          · exact hξnz a haξ h0
        · exact hIξ a haξ b hbξ hadj
    unfold SCProb.hcWeight
    rw [if_pos hIξ, hocc]
    by_cases h1 : IsIndep G (I.image lab ∪ SCProb.occSet ξ)
    · rw [if_pos h1, if_pos (hind_iff.1 h1), hprod]
    · rw [if_neg h1, if_neg (mt hind_iff.2 h1), mul_zero]

/-- Rewriting `Yobs` as `c + linObs` on configurations `combineCfg ξ I`. -/
lemma Yobs_combineCfg {lamLo : ℝ} {lam : V → ℝ} (hlo : 0 < lamLo)
    (hlam : SCCutsPre.LamOK d lamLo lam)
    {a z : V} {s : ℕ} (hs : 2 ≤ s) (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) (hz : lam z ≠ 0)
    {ξ : V → Bool} (hξ : ∀ v ∈ (ballS G d σs lam z s).image (walkFrom G d σs z), ξ v = false)
    (hWξ : SCProb.hcWeight G lam ξ ≠ 0)
    {I : Finset (List (Fin (d + 1)))} (hI : I ⊆ ballS G d σs lam z s) :
    Yobs d lam a z (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I) =
      phiA (lam z / lamc d) (d : ℝ)⁻¹ +
        SCHeat.linObs (-1)
          (fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -phiA (lam z / lamc d) (d : ℝ)⁻¹ else 0)
          I := by
  set S := ballS G d σs lam z s
  set lab := walkFrom G d σs z
  have hinj : Set.InjOn lab (S : Set _) := fun x hx y hy h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hx) (mem_union_left _ hy) h
  have hroot : ([] : List (Fin (d + 1))) ∈ S :=
    (ball_pinTree G d σs hlam (by omega) hz).root_mem
  have hspin_z : spinR (combineCfg d S lab ξ I) z = SCHeat.ind [] I := by
    have hlab0 : lab [] = z := rfl
    have hc := combineCfg_of_mem d hinj hI ξ hroot
    rw [hlab0] at hc
    unfold spinR SCHeat.ind
    rw [hc]; by_cases h : ([] : List (Fin (d + 1))) ∈ I <;> simp [h]
  set c := phiA (lam z / lamc d) (d : ℝ)⁻¹
  set w : Fin (d + 1) → ℝ := fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -c else 0
  unfold Yobs SCHeat.linObs
  rw [hspin_z]
  by_cases hla : lam a = 0
  · have hsum0 : ∑ k : Fin (d + 1), w k * SCHeat.ind [k] I = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [w, hla]
    have ha_notU : a ∉ S.image lab := by
      intro hmem
      obtain ⟨γ, hγ, hγa⟩ := mem_image.1 hmem
      have hlo_a : lamLo ≤ lam (lab γ) := (ball_pinTree G d σs hlam (by omega) hz).lam_lo γ hγ
      rw [hγa, hla] at hlo_a
      linarith
    have ha_false : ξ a = false := by
      by_contra htrue
      have hξa : ξ a = true := by cases h : ξ a <;> simp_all
      have hmem : a ∈ SCProb.occSet ξ := mem_filter.2 ⟨mem_univ _, hξa⟩
      apply hWξ
      unfold SCProb.hcWeight
      split_ifs
      · exact Finset.prod_eq_zero hmem hla
      · rfl
    have hspin_a : spinR (combineCfg d S lab ξ I) a = 0 := by
      unfold spinR; rw [combineCfg_of_notMem d ξ ha_notU, ha_false]; simp
    rw [hsum0, hspin_a]; ring
  · have hsum : ∑ k : Fin (d + 1), w k * SCHeat.ind [k] I = -c * SCHeat.ind [σs.slot z a] I := by
      simp [w, hla, ite_mul]
    have hka_mem : [σs.slot z a] ∈ S := by
      refine mem_image.2 ⟨[z, a], mem_filter.2 ⟨mem_pfrom.2 ⟨rfl, by simp [hadj.ne.symm],
        List.isChain_cons_cons.2 ⟨hadj.symm, List.isChain_singleton _⟩⟩, by simp [hs], ?_⟩,
        by simp [pathWord]⟩
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> assumption
    have hlab_ka : lab [σs.slot z a] = a := by
      simp [lab, walkFrom, σs.jmap_edge hadj.symm]
    have hspin_a : spinR (combineCfg d S lab ξ I) a = SCHeat.ind [σs.slot z a] I := by
      have hc := combineCfg_of_mem d hinj hI ξ hka_mem
      rw [hlab_ka] at hc
      unfold spinR SCHeat.ind
      rw [hc]; by_cases h : [σs.slot z a] ∈ I <;> simp [h]
    rw [hsum, hspin_a]; ring

/-- Splitting a sum over all configurations `τ : V → Bool` into exterior `ξ` and interior `I ⊆ S`. -/
lemma sum_cfg_split (S : Finset (List (Fin (d + 1)))) (lab : List (Fin (d + 1)) → V)
    (hinj : Set.InjOn lab (S : Set _)) (F : (V → Bool) → ℝ) :
    ∑ τ : V → Bool, F τ =
      ∑ ξ ∈ (univ : Finset (V → Bool)).filter (fun ξ => ∀ v ∈ S.image lab, ξ v = false),
        ∑ I ∈ S.powerset, F (combineCfg d S lab ξ I) := by
  rw [← Finset.sum_product']
  symm
  let toCfg : (V → Bool) × Finset (List (Fin (d + 1))) → (V → Bool) :=
    fun p => combineCfg d S lab p.1 p.2
  let fromCfg : (V → Bool) → (V → Bool) × Finset (List (Fin (d + 1))) :=
    fun τ => (fun v => if v ∈ S.image lab then false else τ v,
      S.filter (fun γ => τ (lab γ) = true))
  refine Finset.sum_nbij' toCfg fromCfg ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro τ _
    simp only [fromCfg, mem_product, mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨fun v hv => by simp [hv], Finset.filter_subset _ _⟩
  · intro ⟨ξ, I⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_powerset] at hp
    obtain ⟨hξ, hIS⟩ := hp
    simp only [toCfg, fromCfg, Prod.mk.injEq]
    constructor
    · funext v
      by_cases hv : v ∈ S.image lab
      · rw [if_pos hv, hξ v hv]
      · rw [if_neg hv, combineCfg_of_notMem d ξ hv]
    · ext γ
      simp only [mem_filter]
      constructor
      · rintro ⟨hγS, htrue⟩
        rw [combineCfg_of_mem d hinj hIS ξ hγS, decide_eq_true_eq] at htrue
        exact htrue
      · intro hγI
        refine ⟨hIS hγI, ?_⟩
        rw [combineCfg_of_mem d hinj hIS ξ (hIS hγI), decide_eq_true_eq]
        exact hγI
  · intro τ _
    simp only [toCfg, fromCfg]
    funext v
    by_cases hv : v ∈ S.image lab
    · obtain ⟨γ, hγS, rfl⟩ := mem_image.1 hv
      rw [combineCfg_of_mem d hinj (Finset.filter_subset _ _) _ hγS]
      simp [hγS]
    · rw [combineCfg_of_notMem d _ hv, if_neg hv]
  · intro _ _; rfl

/-- **Consequence 1:** on any positive-mass sphere fibre, `Mproj = c + predObs`. -/
lemma Mproj_eq_predObs {lamLo : ℝ} {lam : V → ℝ} (hlo : 0 < lamLo)
    (hlam : SCCutsPre.LamOK d lamLo lam)
    {a z : V} {s : ℕ} (hs : 2 ≤ s) (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) (hz : lam z ≠ 0)
    (σ : V → Bool)
    (hpos : 0 < ∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then SCProb.hcMu G lam τ else 0) :
    Mproj G d lam a z s σ =
      phiA (lam z / lamc d) (d : ℝ)⁻¹ +
        SCHeat.predObs (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z)
          (fun γ => lam (walkFrom G d σs z γ)) σ (-1)
          (fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -phiA (lam z / lamc d) (d : ℝ)⁻¹ else 0) := by
  set S := ballS G d σs lam z s
  set P := ballP G d σs lam z s
  set lab := walkFrom G d σs z
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (lab γ)
  set c := phiA (lam z / lamc d) (d : ℝ)⁻¹
  set w : Fin (d + 1) → ℝ := fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -c else 0
  set Sσ := SCHeat.pinS S P lab σ
  set Ext := (univ : Finset (V → Bool)).filter (fun ξ => ∀ v ∈ S.image lab, ξ v = false)
  have hinj : Set.InjOn lab (S : Set _) := fun x hx y hy h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hx) (mem_union_left _ hy) h
  have hdisjB : Disjoint (S.image lab) (sphere G z s) := ball_U_disj_sphere G d σs hball
  have hPsub : P.image lab ⊆ sphere G z s := ball_P_sub_sphere G d σs
  have hlam0 : ∀ v, 0 ≤ lam v := l7_lam_nonneg hlo hlam
  -- rewrite `condE` in terms of unnormalized `hcWeight`
  have hZtot : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 : 0 < SCProb.hcWeight G lam (fun _ => false) := by
      unfold SCProb.hcWeight SCProb.occSet
      have hemp : univ.filter (fun v : V => false = true) = ∅ := by ext v; simp
      have hind0 : IsIndep G ∅ := fun a ha => absurd ha (notMem_empty a)
      rw [hemp, if_pos hind0, Finset.prod_empty]
      exact zero_lt_one
    refine lt_of_lt_of_le h1 (Finset.single_le_sum (fun τ _ => ?_) (mem_univ _))
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam0 v
    · exact le_rfl
  -- helper: on `ξ ∈ Ext` agreeing with `σ` on `sphere G z s`, `pinS S P lab ξ = Sσ`
  have hpin_eq : ∀ ξ, (∀ y ∈ sphere G z s, ξ y = σ y) → SCHeat.pinS S P lab ξ = Sσ := by
    intro ξ hξσ
    ext γ
    simp only [Sσ, SCHeat.pinS, mem_filter]
    exact and_congr_right fun _ => forall₂_congr fun δ hδ => forall_congr' fun _ => by
      rw [hξσ (lab δ) (hPsub (mem_image_of_mem lab hδ))]
  -- helper: `combineCfg ξ I` agrees with `ξ` on `sphere G z s`
  have hcomb_B : ∀ ξ I, (∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = ξ y) := fun ξ I y hy =>
    combineCfg_of_notMem d ξ (Finset.disjoint_right.1 hdisjB hy)
  -- factorize numerator and denominator
  set Wext : ℝ := ∑ ξ ∈ Ext, if ∀ y ∈ sphere G z s, ξ y = σ y then SCProb.hcWeight G lam ξ else 0
  have hden_eq : (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then SCProb.hcWeight G lam τ else 0) =
      Wext * SCHeat.hcZ Sσ lamT := by
    rw [sum_cfg_split d S lab hinj]
    have hinner : ∀ ξ ∈ Ext,
        (∑ I ∈ S.powerset,
          if ∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y then
            SCProb.hcWeight G lam (combineCfg d S lab ξ I) else 0) =
        (if ∀ y ∈ sphere G z s, ξ y = σ y then SCProb.hcWeight G lam ξ else 0) *
          SCHeat.hcZ Sσ lamT := by
      intro ξ hξ
      have hξf : ∀ v ∈ S.image lab, ξ v = false := (mem_filter.1 hξ).2
      have hiff : ∀ I, (∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y) ↔
          (∀ y ∈ sphere G z s, ξ y = σ y) := fun I =>
        forall₂_congr fun y hy => by rw [hcomb_B ξ I y hy]
      by_cases hB : ∀ y ∈ sphere G z s, ξ y = σ y
      · rw [if_pos hB]
        have he1 : ∀ I ∈ S.powerset,
            (if ∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y then
              SCProb.hcWeight G lam (combineCfg d S lab ξ I) else 0) =
            SCProb.hcWeight G lam ξ *
              (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sσ then
                ∏ γ ∈ I, lamT γ else 0) := by
          intro I hI
          rw [if_pos ((hiff I).2 hB),
            hcWeight_combineCfg G d σs (by omega) hball hξf (mem_powerset.1 hI),
            hpin_eq ξ hB]
        rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter]
        have hf : S.powerset.filter (fun I => I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sσ) =
            indepSets (SCHeat.treeG (Fin (d + 1))) Sσ := by
          ext I; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
          intro hI
          exact ((SCAn.Poisson.mem_indepSets_iff _).1 hI).1.trans (Finset.filter_subset _ _)
        rw [hf]; unfold SCHeat.hcZ SCHeat.wt SCAn.Poisson.hcWt
        exact (Finset.sum_coe_sort _ _).symm
      · rw [if_neg hB, zero_mul]
        exact Finset.sum_eq_zero fun I _ => by rw [if_neg (mt (hiff I).1 hB)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hnum_eq : (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ * Yobs d lam a z τ else 0) =
      Wext * ∑ I : SCHeat.Cfg Sσ, SCHeat.wt Sσ lamT I * (c + SCHeat.linObs (-1) w I.1) := by
    rw [sum_cfg_split d S lab hinj]
    have hinner : ∀ ξ ∈ Ext,
        (∑ I ∈ S.powerset,
          if ∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y then
            SCProb.hcWeight G lam (combineCfg d S lab ξ I) *
              Yobs d lam a z (combineCfg d S lab ξ I) else 0) =
        (if ∀ y ∈ sphere G z s, ξ y = σ y then SCProb.hcWeight G lam ξ else 0) *
          ∑ I : SCHeat.Cfg Sσ, SCHeat.wt Sσ lamT I * (c + SCHeat.linObs (-1) w I.1) := by
      intro ξ hξ
      have hξf : ∀ v ∈ S.image lab, ξ v = false := (mem_filter.1 hξ).2
      have hiff : ∀ I, (∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y) ↔
          (∀ y ∈ sphere G z s, ξ y = σ y) := fun I =>
        forall₂_congr fun y hy => by rw [hcomb_B ξ I y hy]
      by_cases hB : ∀ y ∈ sphere G z s, ξ y = σ y
      · rw [if_pos hB]
        by_cases hW0 : SCProb.hcWeight G lam ξ = 0
        · rw [hW0, zero_mul]
          refine Finset.sum_eq_zero fun I hI => ?_
          rw [if_pos ((hiff I).2 hB),
            hcWeight_combineCfg G d σs (by omega) hball hξf (mem_powerset.1 hI),
            hW0, zero_mul, zero_mul]
        · have he1 : ∀ I ∈ S.powerset,
              (if ∀ y ∈ sphere G z s, combineCfg d S lab ξ I y = σ y then
                SCProb.hcWeight G lam (combineCfg d S lab ξ I) *
                  Yobs d lam a z (combineCfg d S lab ξ I) else 0) =
              SCProb.hcWeight G lam ξ *
                (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sσ then
                  (∏ γ ∈ I, lamT γ) * (c + SCHeat.linObs (-1) w I) else 0) := by
            intro I hI
            rw [if_pos ((hiff I).2 hB),
              hcWeight_combineCfg G d σs (by omega) hball hξf (mem_powerset.1 hI),
              hpin_eq ξ hB,
              Yobs_combineCfg G d σs hlo hlam hs hadj hball hz hξf hW0 (mem_powerset.1 hI)]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
          have hf : S.powerset.filter (fun I => I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sσ) =
              indepSets (SCHeat.treeG (Fin (d + 1))) Sσ := by
            ext I; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
            intro hI
            exact ((SCAn.Poisson.mem_indepSets_iff _).1 hI).1.trans (Finset.filter_subset _ _)
          rw [hf]; unfold SCHeat.wt SCAn.Poisson.hcWt
          exact (Finset.sum_coe_sort _ _).symm
      · rw [if_neg hB, zero_mul]
        exact Finset.sum_eq_zero fun I _ => by rw [if_neg (mt (hiff I).1 hB)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  -- simplify `Mproj`
  have hM_unnorm : Mproj G d lam a z s σ =
      (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ * Yobs d lam a z τ else 0) /
      (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then SCProb.hcWeight G lam τ else 0) := by
    unfold Mproj SCCutsPre.condE SCProb.hcMu
    have e1 : (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') * Yobs d lam a z τ else 0) =
      (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ * Yobs d lam a z τ else 0) / (∑ τ', SCProb.hcWeight G lam τ') := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
    have e2 : (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') else 0) =
      (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then
        SCProb.hcWeight G lam τ else 0) / (∑ τ', SCProb.hcWeight G lam τ') := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
    rw [e1, e2, div_div_div_cancel_right₀ hZtot.ne']
  have hden_pos : 0 < Wext * SCHeat.hcZ Sσ lamT := by
    rw [← hden_eq]
    have e2 : (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then SCProb.hcMu G lam τ else 0) =
        (∑ τ, if ∀ y ∈ sphere G z s, τ y = σ y then SCProb.hcWeight G lam τ else 0) /
          (∑ τ', SCProb.hcWeight G lam τ') := by
      unfold SCProb.hcMu; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [e2, div_pos_iff_of_pos_right hZtot] at hpos
    exact hpos
  have hWext_ne : Wext ≠ 0 := fun h => by rw [h, zero_mul] at hden_pos; exact lt_irrefl _ hden_pos
  have hZσ_ne : SCHeat.hcZ Sσ lamT ≠ 0 := fun h => by rw [h, mul_zero] at hden_pos; exact lt_irrefl _ hden_pos
  rw [hM_unnorm, hnum_eq, hden_eq, mul_div_mul_left _ _ hWext_ne]
  have hsplit : ∑ I : SCHeat.Cfg Sσ, SCHeat.wt Sσ lamT I * (c + SCHeat.linObs (-1) w I.1) =
      c * SCHeat.hcZ Sσ lamT + ∑ I : SCHeat.Cfg Sσ, SCHeat.wt Sσ lamT I * SCHeat.linObs (-1) w I.1 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold SCHeat.hcZ; ring
  rw [hsplit, add_div, mul_div_cancel_right₀ c hZσ_ne]
  unfold SCHeat.predObs SCHeat.hcE
  rfl

/-- **Consequence 2:** `flipD` on the pinned tree agrees with `flipDiff` on the graph. -/
lemma flipD_eq_flipDiff {lamLo : ℝ} {lam : V → ℝ} (hlo : 0 < lamLo)
    (hlam : SCCutsPre.LamOK d lamLo lam)
    {z : V} {s : ℕ} (hs : 1 ≤ s) (hball : SCCutsPre.FullBall G d z s) (hz : lam z ≠ 0)
    {ξ : V → Bool} (hξ : ∀ v ∈ (ballS G d σs lam z s).image (walkFrom G d σs z), ξ v = false)
    (hWξ : 0 < SCProb.hcWeight G lam ξ)
    (g : (V → Bool) → ℝ)
    {u : List (Fin (d + 1))}
    (hu : u ∈ SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)
    (I : SCHeat.Cfg (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)) :
    SCHeat.flipD (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)
        (fun J => g (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ J)) u I.1 =
      SCCutsPre.flipDiff (SCProb.hcMu G lam) g (walkFrom G d σs z u)
        (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I.1) := by
  have hinj : Set.InjOn (walkFrom G d σs z) ((ballS G d σs lam z s : Finset _) : Set _) :=
    fun x hx y hy h => ball_lab_injOn G d σs hball (mem_union_left _ hx) (mem_union_left _ hy) h
  have hPT := ball_pinTree G d σs hlam hs hz
  have hSξ_sub : SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ ⊆
      ballS G d σs lam z s := Finset.filter_subset _ _
  have hI_sub : I.1 ⊆ ballS G d σs lam z s :=
    ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1.trans hSξ_sub
  have huS : u ∈ ballS G d σs lam z s := hSξ_sub hu
  have hlam0 : ∀ v, 0 ≤ lam v := l7_lam_nonneg hlo hlam
  have hZtot : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    refine lt_of_lt_of_le hWξ (Finset.single_le_sum (fun τ _ => ?_) (mem_univ ξ))
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam0 v
    · exact le_rfl
  have hupd_f : combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ (I.1.erase u) =
      Function.update (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I.1)
        (walkFrom G d σs z u) false := by
    funext v
    by_cases hv : v ∈ (ballS G d σs lam z s).image (walkFrom G d σs z)
    · obtain ⟨γ, hγS, rfl⟩ := mem_image.1 hv
      rw [combineCfg_of_mem d hinj ((Finset.erase_subset _ _).trans hI_sub) ξ hγS]
      by_cases hγu : γ = u
      · subst hγu; simp [Function.update]
      · have hne : walkFrom G d σs z γ ≠ walkFrom G d σs z u := fun h => hγu (hinj hγS huS h)
        rw [Function.update_of_ne hne, combineCfg_of_mem d hinj hI_sub ξ hγS]
        simp [mem_erase, hγu]
    · have hne : v ≠ walkFrom G d σs z u := fun h => hv (h ▸ mem_image_of_mem _ huS)
      rw [combineCfg_of_notMem d ξ hv, Function.update_of_ne hne, combineCfg_of_notMem d ξ hv]
  have hupd_t : combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ (insert u (I.1.erase u)) =
      Function.update (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I.1)
        (walkFrom G d σs z u) true := by
    funext v
    by_cases hv : v ∈ (ballS G d σs lam z s).image (walkFrom G d σs z)
    · obtain ⟨γ, hγS, rfl⟩ := mem_image.1 hv
      rw [combineCfg_of_mem d hinj
        (Finset.insert_subset huS ((Finset.erase_subset _ _).trans hI_sub)) ξ hγS]
      by_cases hγu : γ = u
      · subst hγu; simp [Function.update]
      · have hne : walkFrom G d σs z γ ≠ walkFrom G d σs z u := fun h => hγu (hinj hγS huS h)
        rw [Function.update_of_ne hne, combineCfg_of_mem d hinj hI_sub ξ hγS]
        simp [mem_insert, mem_erase, hγu]
    · have hne : v ≠ walkFrom G d σs z u := fun h => hv (h ▸ mem_image_of_mem _ huS)
      rw [combineCfg_of_notMem d ξ hv, Function.update_of_ne hne, combineCfg_of_notMem d ξ hv]
  have herase_mem := SCHeat.N.h10_erase_mem I.2 u
  have hprod_pos : ∀ J : Finset (List (Fin (d + 1))), J ⊆ ballS G d σs lam z s →
      0 < ∏ γ ∈ J, lam (walkFrom G d σs z γ) :=
    fun J hJS => Finset.prod_pos fun γ hγ => lt_of_lt_of_le hlo (hPT.lam_lo γ (hJS hγ))
  have hf_pos : 0 < SCProb.hcMu G lam
      (Function.update (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I.1)
        (walkFrom G d σs z u) false) := by
    unfold SCProb.hcMu
    rw [div_pos_iff_of_pos_right hZtot, ← hupd_f,
      hcWeight_combineCfg G d σs hs hball hξ ((Finset.erase_subset _ _).trans hI_sub),
      if_pos herase_mem]
    exact mul_pos hWξ (hprod_pos _ ((Finset.erase_subset _ _).trans hI_sub))
  have ht_iff : 0 < SCProb.hcMu G lam
      (Function.update (combineCfg d (ballS G d σs lam z s) (walkFrom G d σs z) ξ I.1)
        (walkFrom G d σs z u) true) ↔
      insert u (I.1.erase u) ∈ indepSets (SCHeat.treeG (Fin (d + 1)))
        (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ) := by
    unfold SCProb.hcMu
    rw [div_pos_iff_of_pos_right hZtot, ← hupd_t,
      hcWeight_combineCfg G d σs hs hball hξ
        (Finset.insert_subset huS ((Finset.erase_subset _ _).trans hI_sub))]
    by_cases hmem : insert u (I.1.erase u) ∈ indepSets (SCHeat.treeG (Fin (d + 1)))
        (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)
    · rw [if_pos hmem]
      exact iff_of_true
        (mul_pos hWξ (hprod_pos _ (Finset.insert_subset huS ((Finset.erase_subset _ _).trans hI_sub))))
        hmem
    · rw [if_neg hmem, mul_zero]; exact iff_of_false (lt_irrefl 0) hmem
  unfold SCHeat.flipD SCCutsPre.flipDiff
  by_cases hmem : insert u (I.1.erase u) ∈ indepSets (SCHeat.treeG (Fin (d + 1)))
      (SCHeat.pinS (ballS G d σs lam z s) (ballP G d σs lam z s) (walkFrom G d σs z) ξ)
  · rw [if_pos hmem, if_pos ⟨ht_iff.2 hmem, hf_pos⟩]
    dsimp only
    rw [hupd_t, hupd_f]
  · rw [if_neg hmem, if_neg (fun h => hmem (ht_iff.1 h.1))]

end TreeBall

/-! ## Section 4: Generalized (H10) with subset split from `SCHeat.heat_H1` -/

/-- Hölder from `ℓ^b` (`b > 2`) to `ℓ²` on an arbitrary subset `A` of level `k`. -/
lemma l7_h1_subset_l2 {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (hd : 2 ≤ d) {b C : ℝ} (hb : 2 < b) (hC : 0 ≤ C)
    (A : Finset (List α)) (k : ℕ) (c : List α → ℝ)
    (h1 : ∑ z ∈ A, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z| ^ b ≤ C) :
    ∑ z ∈ A, (d : ℝ) ^ k * c z ^ 2 ≤
      C ^ (2 / b) * ((A.card : ℝ) * ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdk : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd0 k
  have hdik : (0 : ℝ) < ((d : ℝ)⁻¹) ^ k := pow_pos (inv_pos.2 hd0) k
  have hb0 : 0 < b := by linarith
  set p : ℝ := b / 2 with hp_def
  set q : ℝ := b / (b - 2) with hq_def
  have hp1 : 1 < p := by rw [hp_def]; linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := div_pos hb0 (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    rw [hp_def, hq_def]; field_simp; ring
  let f : List α → ℝ := fun z => (((d : ℝ)⁻¹) ^ k) ^ (1 / p) * |(d : ℝ) ^ k * c z| ^ 2
  let g : List α → ℝ := fun _ => (((d : ℝ)⁻¹) ^ k) ^ (1 / q)
  have hf0 : ∀ z ∈ A, 0 ≤ f z := fun z _ =>
    mul_nonneg (Real.rpow_nonneg hdik.le _) (sq_nonneg _)
  have hg0 : ∀ z ∈ A, 0 ≤ g z := fun _ _ => Real.rpow_nonneg hdik.le _
  have hprod : ∀ z ∈ A, (d : ℝ) ^ k * c z ^ 2 = f z * g z := by
    intro z _
    simp only [f, g]
    have hpow : (((d : ℝ)⁻¹) ^ k) ^ (1 / p) * (((d : ℝ)⁻¹) ^ k) ^ (1 / q) = ((d : ℝ)⁻¹) ^ k := by
      rw [← Real.rpow_add hdik, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hinv : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
    calc (d : ℝ) ^ k * c z ^ 2
        = ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * c z) ^ 2 := by
            rw [mul_pow, pow_two ((d : ℝ) ^ k), ← mul_assoc, ← mul_assoc, hinv, one_mul]
      _ = ((((d : ℝ)⁻¹) ^ k) ^ (1 / p) * (((d : ℝ)⁻¹) ^ k) ^ (1 / q)) *
            |(d : ℝ) ^ k * c z| ^ 2 := by rw [hpow, sq_abs]
      _ = _ := by ring
  have hfp : ∀ z ∈ A, f z ^ p = ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z| ^ b := by
    intro z _
    simp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg hdik.le _) (sq_nonneg _),
      ← Real.rpow_mul hdik.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_natCast |(d : ℝ) ^ k * c z| 2, ← Real.rpow_mul (abs_nonneg _), hp_def]
    congr 2; push_cast; ring
  have hgq : ∀ z ∈ A, g z ^ q = ((d : ℝ)⁻¹) ^ k := by
    intro z _
    simp only [g]
    rw [← Real.rpow_mul hdik.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg A hpq hf0 hg0
  rw [← Finset.sum_congr rfl hprod, Finset.sum_congr rfl hfp, Finset.sum_congr rfl hgq,
    Finset.sum_const, nsmul_eq_mul] at hH
  have h1p : 1 / p = 2 / b := by rw [hp_def]; field_simp
  have h1q : 1 / q = 1 - 2 / b := by rw [hq_def]; field_simp
  rw [h1p, h1q] at hH
  have hS0 : 0 ≤ ∑ z ∈ A, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z| ^ b :=
    Finset.sum_nonneg fun z _ => mul_nonneg hdik.le (Real.rpow_nonneg (abs_nonneg _) _)
  refine hH.trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hdik.le) _))
  exact Real.rpow_le_rpow hS0 h1 (by positivity)

/-- Generalized (H10) with a two-subset split `S1, S2 ⊆ S` (using `SCHeat.heat_H1` at `b > 2`). -/
lemma l7_h10_split {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {b CH1 : ℝ} (hb : 2 < b) (hCH1 : 0 ≤ CH1)
    (hH1 : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
      SCHeat.HeatTree d lamLo S lam → ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
      ∃ c : List α → Finset (List α) → ℝ,
        (∀ I : SCHeat.Cfg S, SCHeat.linObs a0 w I.1 - SCHeat.hcE S lam (SCHeat.linObs a0 w) =
          ∑ z ∈ S, c z (I.1.erase z) * SCHeat.hD lam z I.1) ∧
        (∀ (I : SCHeat.Cfg S) (k : ℕ), ∑ z ∈ SCHeat.level S k,
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ CH1))
    {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hT : SCHeat.HeatTree d lamLo S lam) (s : ℕ) (hs : ∀ z ∈ S, z.length < s)
    (a0 : ℝ) (w : α → ℝ) (hw : |a0| + ∑ i, |w i| ≤ 1)
    (g : Finset (List α) → ℝ)
    (S1 S2 : Finset (List α)) (hS1 : S1 ⊆ S) (hS2 : S2 ⊆ S)
    (hzero : ∀ u ∈ S, u ∉ S1 → u ∉ S2 → ∀ I : SCHeat.Cfg S, SCHeat.flipD S g u I.1 = 0)
    {B1 B2 : ℝ} (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hB1 : ∑ k ∈ range s,
      (((S1.filter (fun z => z.length = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ B1)
    (hB2 : ∑ k ∈ range s,
      (((S2.filter (fun z => z.length = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ B2) :
    (SCHeat.tiltE S lam g (SCHeat.linObs a0 w) - SCHeat.hcE S lam (SCHeat.linObs a0 w)) ^ 2 ≤
      2 * CH1 ^ (2 / b) *
        (B1 * ∑ u ∈ S1, ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2) +
         B2 * ∑ u ∈ S2, ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2)) := by
  obtain ⟨c, hid, hlev⟩ := hH1 α S lam hT a0 w hw
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hT.lam_lo v hv)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hE0 : ∀ I : SCHeat.Cfg S, 0 < Real.exp (g I.1) * SCHeat.wt S lam I := fun I =>
    mul_pos (Real.exp_pos _) (SCAn.Poisson.hcWt_pos (SCHeat.treeG α) hlam I)
  have hemp : (∅ : Finset (List α)) ∈ indepSets (SCHeat.treeG α) S :=
    (SCAn.Poisson.mem_indepSets_iff (SCHeat.treeG α)).2
      ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  have hZ : 0 < ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I :=
    Finset.sum_pos (fun I _ => hE0 I) ⟨⟨∅, hemp⟩, mem_univ _⟩
  set Zn := ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I with hZn
  set m := SCHeat.hcE S lam (SCHeat.linObs a0 w) with hm
  have hX : SCHeat.tiltE S lam g (SCHeat.linObs a0 w) - m =
      (∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
        (SCHeat.linObs a0 w I.1 - m)) / Zn := by
    have e : SCHeat.tiltE S lam g (SCHeat.linObs a0 w) =
        (∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I * SCHeat.linObs a0 w I.1) / Zn :=
      rfl
    rw [e, eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hZn]; ring
  set Rfun : List α → ℝ := fun z =>
    ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
      (|c z (I.1.erase z)| * |SCHeat.flipD S g z I.1|) with hRfun
  have hRfun0 : ∀ z, 0 ≤ Rfun z := fun z =>
    Finset.sum_nonneg fun I _ => mul_nonneg (hE0 I).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbd : |∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
      (SCHeat.linObs a0 w I.1 - m)| ≤ (∑ z ∈ S1, Rfun z) + (∑ z ∈ S2, Rfun z) := by
    have hexp : ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
        (SCHeat.linObs a0 w I.1 - m) =
        ∑ z ∈ S, ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
          (c z (I.1.erase z) * SCHeat.hD lam z I.1) := by
      simp only [hid, mul_sum]; exact sum_comm
    rw [hexp]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ z ∈ S, |∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
          (c z (I.1.erase z) * SCHeat.hD lam z I.1)| ≤ ∑ z ∈ S, Rfun z :=
      sum_le_sum fun z hz => SCHeat.N.h10_flip_sum S lam hlam g z hz (c z)
    have h2 : ∑ z ∈ S, Rfun z = ∑ z ∈ S1 ∪ S2, Rfun z := by
      refine (Finset.sum_subset (Finset.union_subset hS1 hS2) fun z hzS hznot => ?_).symm
      rw [mem_union, not_or] at hznot
      exact Finset.sum_eq_zero fun I _ => by rw [hzero z hzS hznot.1 hznot.2 I, abs_zero, mul_zero, mul_zero]
    have h3 : ∑ z ∈ S1 ∪ S2, Rfun z ≤ (∑ z ∈ S1, Rfun z) + (∑ z ∈ S2, Rfun z) := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun z (_ : z ∈ S1 ∩ S2) => hRfun0 z]
    exact h1.trans (h2 ▸ h3)
  -- Cauchy–Schwarz on one subset `Sr ⊆ S`
  have hCS_sub : ∀ (Sr : Finset (List α)) (hSr : Sr ⊆ S) (Br : ℝ) (hBr0 : 0 ≤ Br),
      (∑ k ∈ range s, (((Sr.filter (fun z => z.length = k)).card : ℝ) *
        ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ Br) →
      (∑ z ∈ Sr, Rfun z) ^ 2 ≤ Zn ^ 2 * (CH1 ^ (2 / b) * Br *
        ∑ u ∈ Sr, ((d : ℝ)⁻¹) ^ u.length *
          SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2)) := by
    intro Sr hSr Br hBr0 hBr
    set T : Finset (SCHeat.Cfg S × List α) := (univ : Finset (SCHeat.Cfg S)) ×ˢ Sr
    set r : SCHeat.Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * SCHeat.wt S lam p.1 *
      (|c p.2 (p.1.1.erase p.2)| * |SCHeat.flipD S g p.2 p.1.1|)
    set f : SCHeat.Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * SCHeat.wt S lam p.1 *
      ((d : ℝ) ^ p.2.length * c p.2 (p.1.1.erase p.2) ^ 2)
    set q : SCHeat.Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * SCHeat.wt S lam p.1 *
      (((d : ℝ)⁻¹) ^ p.2.length * SCHeat.flipD S g p.2 p.1.1 ^ 2)
    have hdd : ∀ k : ℕ, (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := fun k => by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    have hR_eq : ∑ z ∈ Sr, Rfun z = ∑ p ∈ T, r p := by
      rw [sum_product, sum_comm]
    have hCS : (∑ p ∈ T, r p) ^ 2 ≤ (∑ p ∈ T, f p) * ∑ p ∈ T, q p :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul T
        (fun p _ => mul_nonneg (hE0 p.1).le (mul_nonneg (by positivity) (sq_nonneg _)))
        (fun p _ => mul_nonneg (hE0 p.1).le (mul_nonneg (by positivity) (sq_nonneg _)))
        fun p _ => le_of_eq (by
          simp only [r, f, q]
          have h := hdd p.2.length
          calc (Real.exp (g p.1.1) * SCHeat.wt S lam p.1 *
                (|c p.2 (p.1.1.erase p.2)| * |SCHeat.flipD S g p.2 p.1.1|)) ^ 2
              = (Real.exp (g p.1.1) * SCHeat.wt S lam p.1) ^ 2 * c p.2 (p.1.1.erase p.2) ^ 2 *
                  SCHeat.flipD S g p.2 p.1.1 ^ 2 * 1 := by
                rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
            _ = _ := by rw [← h]; ring)
    have hlevel : ∀ I : SCHeat.Cfg S, ∑ z ∈ Sr, (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2 ≤
        CH1 ^ (2 / b) * Br := by
      intro I
      rw [← sum_fiberwise_of_maps_to (s := Sr) (t := range s) (g := List.length)
        (fun z hz => mem_range.2 (hs z (hSr hz)))]
      calc ∑ k ∈ range s, ∑ z ∈ Sr.filter (fun z => z.length = k),
            (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2
          = ∑ k ∈ range s, ∑ z ∈ Sr.filter (fun z => z.length = k),
              (d : ℝ) ^ k * c z (I.1.erase z) ^ 2 :=
            sum_congr rfl fun k _ => sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
        _ ≤ ∑ k ∈ range s, CH1 ^ (2 / b) *
              (((Sr.filter (fun z => z.length = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) := by
            refine sum_le_sum fun k _ => l7_h1_subset_l2 hd hb hCH1 _ k (fun z => c z (I.1.erase z)) ?_
            have hsub : Sr.filter (fun z => z.length = k) ⊆ SCHeat.level S k := fun z hz =>
              mem_filter.2 ⟨hSr (mem_filter.1 hz).1, (mem_filter.1 hz).2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
              mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)).trans (hlev I k)
        _ = CH1 ^ (2 / b) * ∑ k ∈ range s,
              (((Sr.filter (fun z => z.length = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) := by
            rw [← Finset.mul_sum]
        _ ≤ CH1 ^ (2 / b) * Br := mul_le_mul_of_nonneg_left hBr (Real.rpow_nonneg hCH1 _)
    have hsumf : ∑ p ∈ T, f p ≤ Zn * (CH1 ^ (2 / b) * Br) := by
      rw [sum_product]
      calc ∑ I : SCHeat.Cfg S, ∑ z ∈ Sr, f (I, z)
          = ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
              ∑ z ∈ Sr, (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2 :=
            sum_congr rfl fun I _ => by rw [mul_sum]
        _ ≤ ∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I * (CH1 ^ (2 / b) * Br) :=
            sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hlevel I) (hE0 I).le
        _ = Zn * (CH1 ^ (2 / b) * Br) := (sum_mul _ _ _).symm
    have hsumq : ∑ p ∈ T, q p = Zn * ∑ u ∈ Sr, ((d : ℝ)⁻¹) ^ u.length *
        SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2) := by
      rw [sum_product, sum_comm, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      have e : SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2) =
          (∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
            SCHeat.flipD S g u I.1 ^ 2) / Zn := rfl
      rw [e, mul_left_comm, mul_div_cancel₀ _ hZ.ne', mul_sum]
      exact sum_congr rfl fun I _ => by simp only [q]; ring
    have hq0 : 0 ≤ ∑ p ∈ T, q p :=
      sum_nonneg fun p _ => mul_nonneg (hE0 p.1).le (mul_nonneg (by positivity) (sq_nonneg _))
    rw [hR_eq]
    calc (∑ p ∈ T, r p) ^ 2 ≤ (∑ p ∈ T, f p) * ∑ p ∈ T, q p := hCS
      _ ≤ Zn * (CH1 ^ (2 / b) * Br) * ∑ p ∈ T, q p := mul_le_mul_of_nonneg_right hsumf hq0
      _ = Zn ^ 2 * (CH1 ^ (2 / b) * Br * ∑ u ∈ Sr, ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2)) := by rw [hsumq]; ring
  have h1 := hCS_sub S1 hS1 B1 hB10 hB1
  have h2 := hCS_sub S2 hS2 B2 hB20 hB2
  have hsq : (∑ I : SCHeat.Cfg S, Real.exp (g I.1) * SCHeat.wt S lam I *
      (SCHeat.linObs a0 w I.1 - m)) ^ 2 ≤ 2 * (∑ z ∈ S1, Rfun z) ^ 2 + 2 * (∑ z ∈ S2, Rfun z) ^ 2 := by
    rw [← sq_abs]
    have hle := pow_le_pow_left₀ (abs_nonneg _) hbd 2
    nlinarith [sq_nonneg ((∑ z ∈ S1, Rfun z) - (∑ z ∈ S2, Rfun z))]
  rw [hX, div_pow, div_le_iff₀ (pow_pos hZ 2)]
  nlinarith

/-- Averaging `l7_h10_split` over exterior configurations via Jensen's inequality. -/
lemma l7_expect_sub_Mproj_sq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σs : SlotLabel G d)
    {lamLo b CH1 : ℝ} (hlo : 0 < lamLo) (hb : 2 < b) (hCH1 : 0 ≤ CH1)
    (hH1 : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
      SCHeat.HeatTree d lamLo S lam → ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
      ∃ c : List α → Finset (List α) → ℝ,
        (∀ I : SCHeat.Cfg S, SCHeat.linObs a0 w I.1 - SCHeat.hcE S lam (SCHeat.linObs a0 w) =
          ∑ z ∈ S, c z (I.1.erase z) * SCHeat.hD lam z I.1) ∧
        (∀ (I : SCHeat.Cfg S) (k : ℕ), ∑ z ∈ SCHeat.level S k,
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ CH1))
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {a z : V} {s : ℕ} (hs : 2 ≤ s) (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) (hz : lam z ≠ 0)
    (hc0 : 0 ≤ phiA (lam z / lamc d) (d : ℝ)⁻¹) (hc1 : phiA (lam z / lamc d) (d : ℝ)⁻¹ ≤ 1)
    (g : (V → Bool) → ℝ)
    (P1 P2 : V → Prop) [DecidablePred P1] [DecidablePred P2]
    (hzero : ∀ y : V, ¬ P1 y → ¬ P2 y → ∀ τ, SCCutsPre.flipDiff (SCProb.hcMu G lam) g y τ = 0)
    {B1 B2 : ℝ} (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hB1 : ∑ k ∈ range s,
      ((((ballS G d σs lam z s).filter (fun u => P1 (walkFrom G d σs z u) ∧ u.length = k)).card : ℝ) *
        ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ B1)
    (hB2 : ∑ k ∈ range s,
      ((((ballS G d σs lam z s).filter (fun u => P2 (walkFrom G d σs z u) ∧ u.length = k)).card : ℝ) *
        ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ B2) :
    (SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g) (Yobs d lam a z) -
        SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g) (Mproj G d lam a z s)) ^ 2 ≤
      8 * CH1 ^ (2 / b) *
        (B1 * ∑ u ∈ (ballS G d σs lam z s).filter (fun u => P1 (walkFrom G d σs z u)),
            ((d : ℝ)⁻¹) ^ u.length * SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g)
              (fun τ => SCCutsPre.flipDiff (SCProb.hcMu G lam) g (walkFrom G d σs z u) τ ^ 2) +
         B2 * ∑ u ∈ (ballS G d σs lam z s).filter (fun u => P2 (walkFrom G d σs z u)),
            ((d : ℝ)⁻¹) ^ u.length * SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g)
              (fun τ => SCCutsPre.flipDiff (SCProb.hcMu G lam) g (walkFrom G d σs z u) τ ^ 2)) := by
  set S := ballS G d σs lam z s
  set P := ballP G d σs lam z s
  set lab := walkFrom G d σs z
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (lab γ)
  set c := phiA (lam z / lamc d) (d : ℝ)⁻¹
  set w : Fin (d + 1) → ℝ := fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -c else 0
  set μ := SCProb.hcMu G lam
  set ν := SCProb.tilt μ g
  set Ext := (univ : Finset (V → Bool)).filter (fun ξ => ∀ v ∈ S.image lab, ξ v = false)
  have hlam0 : ∀ v, 0 ≤ lam v := l7_lam_nonneg hlo hlam
  have hPT := ball_pinTree G d σs (s := s) hlam (by omega) hz
  have hinj : Set.InjOn lab (S : Set _) := fun x hx y hy h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hx) (mem_union_left _ hy) h
  have hdisjB : Disjoint (S.image lab) (sphere G z s) := ball_U_disj_sphere G d σs hball
  -- Unnormalized tilted weights
  have hW_nn : ∀ τ : V → Bool, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam0 v
    · exact le_rfl
  have hZ0 : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 : 0 < SCProb.hcWeight G lam (fun _ => false) := by
      unfold SCProb.hcWeight SCProb.occSet
      have hemp : univ.filter (fun v : V => false = true) = ∅ := by ext v; simp
      have hind0 : IsIndep G ∅ := fun x hx => absurd hx (notMem_empty x)
      rw [hemp, if_pos hind0, Finset.prod_empty]; exact zero_lt_one
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun τ _ => hW_nn τ) (mem_univ _))
  set Zg := ∑ τ, SCProb.hcWeight G lam τ * Real.exp (g τ) with hZg
  have hZg_pos : 0 < Zg := by
    have h1 : 0 < SCProb.hcWeight G lam (fun _ => false) * Real.exp (g (fun _ => false)) := by
      have h0 : 0 < SCProb.hcWeight G lam (fun _ => false) := by
        unfold SCProb.hcWeight SCProb.occSet
        have hemp : univ.filter (fun v : V => false = true) = ∅ := by ext v; simp
        have hind0 : IsIndep G ∅ := fun x hx => absurd hx (notMem_empty x)
        rw [hemp, if_pos hind0, Finset.prod_empty]; exact zero_lt_one
      exact mul_pos h0 (Real.exp_pos _)
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (fun τ _ => mul_nonneg (hW_nn τ) (Real.exp_pos _).le) (mem_univ _))
  have hν_eq : ∀ τ, ν τ = SCProb.hcWeight G lam τ * Real.exp (g τ) / Zg := fun τ => by
    simp only [ν, μ, SCProb.tilt, SCProb.hcMu, Zg]
    have e : ∑ ω', SCProb.hcWeight G lam ω' / (∑ τ', SCProb.hcWeight G lam τ') * Real.exp (g ω') =
        (∑ ω', SCProb.hcWeight G lam ω' * Real.exp (g ω')) / (∑ τ', SCProb.hcWeight G lam τ') := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω' _ => by ring
    rw [e, div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ0.ne']
  -- Exterior fibre weights `p ξ` and expectations
  let Zξ : (V → Bool) → ℝ := fun ξ =>
    ∑ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
      Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I
  let pξ : (V → Bool) → ℝ := fun ξ => SCProb.hcWeight G lam ξ * Zξ ξ / Zg
  have hZξ_pos : ∀ ξ, 0 < Zξ ξ := fun ξ => by
    have hHT := hPT.heat lab ξ
    have hlam' : ∀ v ∈ SCHeat.pinS S P lab ξ, 0 < lamT v := fun v hv =>
      lt_of_lt_of_le hlo (hHT.lam_lo v hv)
    have hemp : (∅ : Finset (List (Fin (d + 1)))) ∈
        indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S P lab ξ) :=
      (SCAn.Poisson.mem_indepSets_iff _).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
    exact Finset.sum_pos (fun I _ => mul_pos (Real.exp_pos _)
      (SCAn.Poisson.hcWt_pos _ hlam' I)) ⟨⟨∅, hemp⟩, mem_univ _⟩
  have hpξ_nn : ∀ ξ, 0 ≤ pξ ξ := fun ξ =>
    div_nonneg (mul_nonneg (hW_nn ξ) (hZξ_pos ξ).le) hZg_pos.le
  -- General disintegration of `expect ν f` over `ξ ∈ Ext`
  have hdisint : ∀ f : (V → Bool) → ℝ, SCPositive.expect ν f =
      ∑ ξ ∈ Ext, pξ ξ * SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT
        (fun J => g (combineCfg d S lab ξ J)) (fun J => f (combineCfg d S lab ξ J)) := by
    intro f
    unfold SCPositive.expect
    simp_rw [hν_eq]
    rw [sum_cfg_split d S lab hinj]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξf : ∀ v ∈ S.image lab, ξ v = false := (mem_filter.1 hξ).2
    have hinner : ∑ I ∈ S.powerset,
        SCProb.hcWeight G lam (combineCfg d S lab ξ I) *
          Real.exp (g (combineCfg d S lab ξ I)) / Zg * f (combineCfg d S lab ξ I) =
        (SCProb.hcWeight G lam ξ / Zg) *
          ∑ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
            Real.exp (g (combineCfg d S lab ξ I.1)) *
              SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I * f (combineCfg d S lab ξ I.1) := by
      have he1 : ∀ I ∈ S.powerset,
          SCProb.hcWeight G lam (combineCfg d S lab ξ I) *
            Real.exp (g (combineCfg d S lab ξ I)) / Zg * f (combineCfg d S lab ξ I) =
          (SCProb.hcWeight G lam ξ / Zg) *
            (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S P lab ξ) then
              Real.exp (g (combineCfg d S lab ξ I)) * (∏ γ ∈ I, lamT γ) *
                f (combineCfg d S lab ξ I) else 0) := by
        intro I hI
        rw [hcWeight_combineCfg G d σs (by omega) hball hξf (mem_powerset.1 hI)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hf : S.powerset.filter
          (fun I => I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S P lab ξ)) =
          indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S P lab ξ) := by
        ext I; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        intro hI
        exact ((SCAn.Poisson.mem_indepSets_iff _).1 hI).1.trans (Finset.filter_subset _ _)
      rw [hf]; unfold SCHeat.wt SCAn.Poisson.hcWt
      exact (Finset.sum_coe_sort _ _).symm
    rw [hinner]
    have hZne : Zξ ξ ≠ 0 := (hZξ_pos ξ).ne'
    show SCProb.hcWeight G lam ξ / Zg * _ =
      SCProb.hcWeight G lam ξ * Zξ ξ / Zg * (_ / Zξ ξ)
    field_simp
  have hpξ_sum : ∑ ξ ∈ Ext, pξ ξ = 1 := by
    have h1 := hdisint (fun _ => 1)
    have hν1 : SCPositive.expect ν (fun _ => 1) = 1 := by
      unfold SCPositive.expect; simp only [mul_one]
      exact (l7_tilt_props G hlam0 g).2.2.1
    rw [hν1] at h1
    have hte1 : ∀ ξ, SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT
        (fun J => g (combineCfg d S lab ξ J)) (fun _ => 1) = 1 := fun ξ => by
      unfold SCHeat.tiltE; simp only [mul_one]; exact div_self (hZξ_pos ξ).ne'
    simp only [hte1, mul_one] at h1
    exact h1.symm
  -- Rewrite `E_ν Y - E_ν M` via `hdisint`
  let X : (V → Bool) → ℝ := fun ξ =>
    SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
      (SCHeat.linObs (-1) w) -
    SCHeat.hcE (SCHeat.pinS S P lab ξ) lamT (SCHeat.linObs (-1) w)
  have hdiff : SCPositive.expect ν (Yobs d lam a z) - SCPositive.expect ν (Mproj G d lam a z s) =
      ∑ ξ ∈ Ext, pξ ξ * X ξ := by
    have e1 : SCPositive.expect ν (Yobs d lam a z) - SCPositive.expect ν (Mproj G d lam a z s) =
        SCPositive.expect ν (fun τ => Yobs d lam a z τ - Mproj G d lam a z s τ) := by
      unfold SCPositive.expect; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [e1, hdisint]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξf : ∀ v ∈ S.image lab, ξ v = false := (mem_filter.1 hξ).2
    rcases (hW_nn ξ).eq_or_lt with hW0 | hWpos
    · have hp0 : pξ ξ = 0 := by simp [pξ, ← hW0]
      rw [hp0, zero_mul, zero_mul]
    · congr 1
      have hfib_pos : 0 < ∑ τ, if ∀ y ∈ sphere G z s, τ y = ξ y then μ τ else 0 := by
        have hμξ : 0 < μ ξ := div_pos hWpos hZ0
        refine lt_of_lt_of_le hμξ ?_
        have := Finset.single_le_sum (s := (univ : Finset (V → Bool)))
          (f := fun τ => if ∀ y ∈ sphere G z s, τ y = ξ y then μ τ else 0)
          (fun τ _ => by split_ifs <;> [exact hcMu_nonneg G hlam0 τ; exact le_rfl]) (mem_univ ξ)
        simpa using this
      have hMξ : Mproj G d lam a z s ξ = c + SCHeat.hcE (SCHeat.pinS S P lab ξ) lamT (SCHeat.linObs (-1) w) :=
        Mproj_eq_predObs G d σs hlo hlam hs hadj hball hz ξ hfib_pos
      have hM_comb : ∀ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
          Mproj G d lam a z s (combineCfg d S lab ξ I.1) = Mproj G d lam a z s ξ := fun I => by
        unfold Mproj SCCutsPre.condE
        have hag : ∀ y ∈ sphere G z s, combineCfg d S lab ξ I.1 y = ξ y := fun y hy =>
          combineCfg_of_notMem d ξ (Finset.disjoint_right.1 hdisjB hy)
        have hiff : ∀ τ : V → Bool, (∀ y ∈ sphere G z s, τ y = combineCfg d S lab ξ I.1 y) ↔
            (∀ y ∈ sphere G z s, τ y = ξ y) := fun τ =>
          forall₂_congr fun y hy => by rw [hag y hy]
        simp only [hiff]
      have hY_comb : ∀ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
          Yobs d lam a z (combineCfg d S lab ξ I.1) = c + SCHeat.linObs (-1) w I.1 := fun I =>
        Yobs_combineCfg G d σs hlo hlam hs hadj hball hz hξf hWpos.ne'
          (((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1.trans (Finset.filter_subset _ _))
      dsimp only [X]
      unfold SCHeat.tiltE
      dsimp only
      have hnum : ∑ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
          Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I *
            (Yobs d lam a z (combineCfg d S lab ξ I.1) - Mproj G d lam a z s (combineCfg d S lab ξ I.1)) =
          (∑ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
            Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I *
              SCHeat.linObs (-1) w I.1) -
          Zξ ξ * SCHeat.hcE (SCHeat.pinS S P lab ξ) lamT (SCHeat.linObs (-1) w) := by
        simp_rw [hY_comb, hM_comb, hMξ]
        have : ∀ I : SCHeat.Cfg (SCHeat.pinS S P lab ξ),
            Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I *
              (c + SCHeat.linObs (-1) w I.1 -
                (c + SCHeat.hcE (SCHeat.pinS S P lab ξ) lamT (SCHeat.linObs (-1) w))) =
            Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I *
              SCHeat.linObs (-1) w I.1 -
            Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt (SCHeat.pinS S P lab ξ) lamT I *
              SCHeat.hcE (SCHeat.pinS S P lab ξ) lamT (SCHeat.linObs (-1) w) := fun I => by ring
        rw [Finset.sum_congr rfl fun I _ => this I, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hnum, sub_div, mul_div_cancel_left₀ _ (hZξ_pos ξ).ne']
  -- Apply Jensen on `Ext`
  have hjensen : (∑ ξ ∈ Ext, pξ ξ * X ξ) ^ 2 ≤ ∑ ξ ∈ Ext, pξ ξ * X ξ ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ext
      (r := fun ξ => pξ ξ * X ξ) (f := pξ) (g := fun ξ => pξ ξ * X ξ ^ 2)
      (fun ξ _ => hpξ_nn ξ)
      (fun ξ _ => mul_nonneg (hpξ_nn ξ) (sq_nonneg (X ξ)))
      (fun ξ _ => le_of_eq (by ring))
    rw [hpξ_sum, one_mul] at hcs
    exact hcs
  -- Bound `X ξ ^ 2` via `l7_h10_split` for each `ξ ∈ Ext` with `0 < hcWeight G lam ξ`
  have hobs_bd : |(-1 / 2 : ℝ)| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    have hsum : ∑ k : Fin (d + 1), |w k / 2| ≤ c / 2 := by
      by_cases hla : lam a = 0
      · have : ∑ k : Fin (d + 1), |w k / 2| = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [w, hla]
        rw [this]; linarith
      · have : ∑ k : Fin (d + 1), |w k / 2| = |-c / 2| := by
          rw [Finset.sum_eq_single (σs.slot z a)]
          · simp [w, hla]
          · intro k _ hk; simp [w, hk]
          · intro h; exact absurd (mem_univ _) h
        rw [this, neg_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ c / 2)]
    have : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith
  have hX_bd : ∀ ξ ∈ Ext, pξ ξ * X ξ ^ 2 ≤
      pξ ξ * (8 * CH1 ^ (2 / b) *
        (B1 * ∑ u ∈ S.filter (fun u => P1 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) +
         B2 * ∑ u ∈ S.filter (fun u => P2 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2))) := by
    intro ξ hξ
    have hξf : ∀ v ∈ S.image lab, ξ v = false := (mem_filter.1 hξ).2
    rcases (hW_nn ξ).eq_or_lt with hW0 | hWpos
    · have hp0 : pξ ξ = 0 := by simp [pξ, ← hW0]
      rw [hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hpξ_nn ξ)
      set Sξ := SCHeat.pinS S P lab ξ
      have hSξ_sub : Sξ ⊆ S := Finset.filter_subset _ _
      have hX_scale : X ξ = 2 * (SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
            (SCHeat.linObs (-1 / 2) (fun k => w k / 2)) -
          SCHeat.hcE Sξ lamT (SCHeat.linObs (-1 / 2) (fun k => w k / 2))) := by
        have hlin : ∀ J, SCHeat.linObs (-1) w J =
            2 * SCHeat.linObs (-1 / 2) (fun k => w k / 2) J := fun J => by
          unfold SCHeat.linObs; rw [mul_add, Finset.mul_sum]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun k _ => by ring
        have ht : SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
            (SCHeat.linObs (-1) w) = 2 * SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (SCHeat.linObs (-1 / 2) (fun k => w k / 2)) := by
          unfold SCHeat.tiltE
          simp_rw [hlin, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, mul_div_assoc]
        have hh : SCHeat.hcE Sξ lamT (SCHeat.linObs (-1) w) =
            2 * SCHeat.hcE Sξ lamT (SCHeat.linObs (-1 / 2) (fun k => w k / 2)) := by
          unfold SCHeat.hcE
          simp_rw [hlin, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, mul_div_assoc]
        change SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J)) (SCHeat.linObs (-1) w) -
          SCHeat.hcE Sξ lamT (SCHeat.linObs (-1) w) = _
        rw [ht, hh]; ring
      rw [hX_scale, mul_pow]
      set S1ξ := Sξ.filter (fun u => P1 (lab u))
      set S2ξ := Sξ.filter (fun u => P2 (lab u))
      have hflip_eq : ∀ u ∈ Sξ, ∀ I : SCHeat.Cfg Sξ,
          SCHeat.flipD Sξ (fun J => g (combineCfg d S lab ξ J)) u I.1 =
            SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ I.1) := fun u hu I =>
        flipD_eq_flipDiff G d σs hlo hlam (by omega) hball hz hξf hWpos g hu I
      have hsubB : ∀ (Pr : V → Prop) [DecidablePred Pr] (Br : ℝ),
          (∑ k ∈ range s,
            (((S.filter (fun u => Pr (lab u) ∧ u.length = k)).card : ℝ) *
              ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ Br) →
          ∑ k ∈ range s,
            ((((Sξ.filter (fun u => Pr (lab u))).filter (fun u => u.length = k)).card : ℝ) *
              ((d : ℝ)⁻¹) ^ k) ^ (1 - 2 / b) ≤ Br := by
        intro Pr _ Br hBr
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) hBr
        have hsub : (Sξ.filter (fun u => Pr (lab u))).filter (fun u => u.length = k) ⊆
            S.filter (fun u => Pr (lab u) ∧ u.length = k) := fun u hu => by
          simp only [mem_filter] at hu ⊢
          exact ⟨hSξ_sub hu.1.1, hu.1.2, hu.2⟩
        have h12b : 0 ≤ 1 - 2 / b := by
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub)) (by positivity))
          h12b
      have h10 := l7_h10_split hd hlo hb hCH1 hH1 Sξ lamT (hPT.heat lab ξ) s
        (fun u hu => ballS_len G d σs (by omega) (hSξ_sub hu))
        (-1 / 2) (fun k => w k / 2) hobs_bd (fun J => g (combineCfg d S lab ξ J))
        S1ξ S2ξ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun u hu h1 h2 I => by
          have hp1 : ¬ P1 (lab u) := fun h => h1 (mem_filter.2 ⟨hu, h⟩)
          have hp2 : ¬ P2 (lab u) := fun h => h2 (mem_filter.2 ⟨hu, h⟩)
          rw [hflip_eq u hu I]
          exact hzero (lab u) hp1 hp2 _)
        hB10 hB20 (hsubB P1 B1 hB1) (hsubB P2 B2 hB2)
      -- Compare each `Srξ` sum to `S.filter Pr` using `hflip_eq`
      have hterm_le : ∀ (Pr : V → Prop) [DecidablePred Pr],
          ∑ u ∈ Sξ.filter (fun u => Pr (lab u)), ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCHeat.flipD Sξ (fun J' => g (combineCfg d S lab ξ J')) u J ^ 2) ≤
          ∑ u ∈ S.filter (fun u => Pr (lab u)), ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) := by
        intro Pr _
        have heq : ∀ u ∈ Sξ.filter (fun u => Pr (lab u)),
            SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCHeat.flipD Sξ (fun J' => g (combineCfg d S lab ξ J')) u J ^ 2) =
            SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) := fun u hu =>
          congrArg (· / _)
            (Finset.sum_congr rfl fun I _ =>
              congrArg (fun x => Real.exp (g (combineCfg d S lab ξ I.1)) * SCHeat.wt Sξ lamT I * x ^ 2)
                (hflip_eq u (mem_filter.1 hu).1 I))
        rw [Finset.sum_congr rfl fun u hu => by rw [heq u hu]]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu => mem_filter.2 ⟨hSξ_sub (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩) ?_
        intro u _ _
        refine mul_nonneg (by positivity) (div_nonneg ?_ (hZξ_pos ξ).le)
        refine Finset.sum_nonneg fun I _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (sq_nonneg _)
        exact Finset.prod_nonneg fun γ hγ =>
          (lt_of_lt_of_le hlo ((hPT.heat lab ξ).lam_lo γ (((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1 hγ))).le
      have h1' := hterm_le P1
      have h2' := hterm_le P2
      have hCH0 : 0 ≤ CH1 ^ (2 / b) := Real.rpow_nonneg hCH1 _
      calc (2 : ℝ) ^ 2 * (SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
              (SCHeat.linObs (-1 / 2) (fun k => w k / 2)) -
            SCHeat.hcE Sξ lamT (SCHeat.linObs (-1 / 2) (fun k => w k / 2))) ^ 2
          ≤ 4 * (2 * CH1 ^ (2 / b) *
              (B1 * ∑ u ∈ S1ξ, ((d : ℝ)⁻¹) ^ u.length *
                  SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
                    (fun J => SCHeat.flipD Sξ (fun J' => g (combineCfg d S lab ξ J')) u J ^ 2) +
               B2 * ∑ u ∈ S2ξ, ((d : ℝ)⁻¹) ^ u.length *
                  SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
                    (fun J => SCHeat.flipD Sξ (fun J' => g (combineCfg d S lab ξ J')) u J ^ 2))) := by
            rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
            exact mul_le_mul_of_nonneg_left h10 (by norm_num)
        _ ≤ 8 * CH1 ^ (2 / b) *
              (B1 * ∑ u ∈ S.filter (fun u => P1 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
                  SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
                    (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) +
               B2 * ∑ u ∈ S.filter (fun u => P2 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
                  SCHeat.tiltE Sξ lamT (fun J => g (combineCfg d S lab ξ J))
                    (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2)) := by
            have hadd := add_le_add (mul_le_mul_of_nonneg_left h1' hB10)
              (mul_le_mul_of_nonneg_left h2' hB20)
            nlinarith only [hCH0, hadd]
  -- Sum over `ξ ∈ Ext` and reassemble via `hdisint`
  rw [hdiff]
  refine hjensen.trans ((Finset.sum_le_sum hX_bd).trans (le_of_eq ?_))
  have hswap : ∀ (Pr : V → Prop) [DecidablePred Pr],
      ∑ ξ ∈ Ext, pξ ξ * ∑ u ∈ S.filter (fun u => Pr (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
          (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) =
      ∑ u ∈ S.filter (fun u => Pr (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (lab u) τ ^ 2) := by
    intro Pr _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hdisint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  simp_rw [mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib]
  have e1 : ∑ ξ ∈ Ext, pξ ξ * 8 * CH1 ^ (2 / b) * B1 *
      ∑ u ∈ S.filter (fun u => P1 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
          (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) =
      8 * CH1 ^ (2 / b) * (B1 * ∑ u ∈ S.filter (fun u => P1 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (lab u) τ ^ 2)) := by
    rw [← hswap P1, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have e2 : ∑ ξ ∈ Ext, pξ ξ * 8 * CH1 ^ (2 / b) * B2 *
      ∑ u ∈ S.filter (fun u => P2 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCHeat.tiltE (SCHeat.pinS S P lab ξ) lamT (fun J => g (combineCfg d S lab ξ J))
          (fun J => SCCutsPre.flipDiff μ g (lab u) (combineCfg d S lab ξ J) ^ 2) =
      8 * CH1 ^ (2 / b) * (B2 * ∑ u ∈ S.filter (fun u => P2 (lab u)), ((d : ℝ)⁻¹) ^ u.length *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (lab u) τ ^ 2)) := by
    rw [← hswap P2, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  rw [e1, e2]; ring

/-! ## Section 5: Single-scale (H12) + Duality + Multi-scale gradient bound -/

/-- Pointwise sensitivity bound on `Mproj` from `SCHeat.heat_H12` (`b = 2, Kbal = 1, Δ = 1`). -/
lemma l7_flipDiff_Mproj_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σs : SlotLabel G d)
    {lamLo C12 C12' : ℝ} {C012 : ℕ} (hlo : 0 < lamLo) (hC12 : 0 ≤ C12) (hC12' : 0 ≤ C12')
    (hH12 : ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type) [DecidableEq Z]
      (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
      SCHeat.PinTree d lamLo S P lam → SCHeat.IsBalanced 1 S P → SCHeat.MultBound 1 P lab →
      ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
        (∀ y : Z, |SCHeat.predObs S P lab lam (Function.update τ y true) a0 w -
            SCHeat.predObs S P lab lam (Function.update τ y false) a0 w| ≤
          ∑ γ ∈ P.filter (fun γ => lab γ = y), C12 * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C012 γ) ∧
        (∀ k : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = k), ((d : ℝ)⁻¹) ^ k *
            ((d : ℝ) ^ k * (C12 * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C012 γ)) ^ (2 : ℝ) ≤ C12'))
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {a z : V} {s : ℕ} (hs : 2 ≤ s) (hadj : G.Adj a z)
    (hball : SCCutsPre.FullBall G d z s) (hz : lam z ≠ 0)
    (hc0 : 0 ≤ phiA (lam z / lamc d) (d : ℝ)⁻¹) (hc1 : phiA (lam z / lamc d) (d : ℝ)⁻¹ ≤ 1)
    (σ : V → Bool) :
    ∃ T : List (Fin (d + 1)) → ℝ, (∀ γ, 0 ≤ T γ) ∧
      (∀ y : V, |SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam a z s) y σ| ≤
        2 * ∑ γ ∈ (ballP G d σs lam z s).filter (fun γ => walkFrom G d σs z γ = y), T γ) ∧
      ∑ γ ∈ ballP G d σs lam z s, T γ ^ 2 ≤ C12' * ((d : ℝ)⁻¹) ^ s := by
  set S := ballS G d σs lam z s
  set P := ballP G d σs lam z s
  set lab := walkFrom G d σs z
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (lab γ)
  set c := phiA (lam z / lamc d) (d : ℝ)⁻¹
  set w : Fin (d + 1) → ℝ := fun k => if k = σs.slot z a ∧ lam a ≠ 0 then -c else 0
  have hobs_bd : |(-1 / 2 : ℝ)| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    have hsum : ∑ k : Fin (d + 1), |w k / 2| ≤ c / 2 := by
      by_cases hla : lam a = 0
      · have : ∑ k : Fin (d + 1), |w k / 2| = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [w, hla]
        rw [this]; linarith
      · have : ∑ k : Fin (d + 1), |w k / 2| = |-c / 2| := by
          rw [Finset.sum_eq_single (σs.slot z a)]
          · simp [w, hla]
          · intro k _ hk; simp [w, hk]
          · intro h; exact absurd (mem_univ _) h
        rw [this, neg_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ c / 2)]
    have : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith
  obtain ⟨hflip, hlev⟩ := hH12 (Fin (d + 1)) V S P lab lamT
    (ball_pinTree G d σs hlam (by omega) hz) (ball_isBalanced G d σs)
    (ball_multBound G d σs hball) (-1 / 2) (fun k => w k / 2) hobs_bd σ
  set T : List (Fin (d + 1)) → ℝ := fun γ =>
    C12 * SCRP.truncRoute (SCHeat.msgW S P lab lamT σ) C012 γ
  have hT0 : ∀ γ, 0 ≤ T γ := fun γ =>
    mul_nonneg hC12 (SCRP.truncRoute_nonneg (SCHeat.msgW_nonneg S P lab lamT σ) C012 γ)
  refine ⟨T, hT0, fun y => ?_, ?_⟩
  · have hlam0 : ∀ v, 0 ≤ lam v := l7_lam_nonneg hlo hlam
    unfold SCCutsPre.flipDiff
    split_ifs with hfeas
    · obtain ⟨ht_pos, hf_pos⟩ := hfeas
      have hden : ∀ τ₀ : V → Bool, 0 < SCProb.hcMu G lam τ₀ →
          0 < ∑ τ, if ∀ u ∈ sphere G z s, τ u = τ₀ u then SCProb.hcMu G lam τ else 0 :=
        fun τ₀ hpos => lt_of_lt_of_le hpos (by
          have := Finset.single_le_sum (s := (univ : Finset (V → Bool)))
            (f := fun τ => if ∀ u ∈ sphere G z s, τ u = τ₀ u then SCProb.hcMu G lam τ else 0)
            (fun τ _ => by split_ifs <;> [exact hcMu_nonneg G hlam0 τ; exact le_rfl]) (mem_univ τ₀)
          simpa using this)
      have hMt := Mproj_eq_predObs G d σs hlo hlam hs hadj hball hz _ (hden _ ht_pos)
      have hMf := Mproj_eq_predObs G d σs hlo hlam hs hadj hball hz _ (hden _ hf_pos)
      have hscale : ∀ τ₀, SCHeat.predObs S P lab lamT τ₀ (-1) w =
          2 * SCHeat.predObs S P lab lamT τ₀ (-1 / 2) (fun k => w k / 2) := fun τ₀ => by
        unfold SCHeat.predObs
        rw [SCHeat.hcE_linObs, SCHeat.hcE_linObs, mul_add, Finset.mul_sum]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun k _ => by ring
      rw [hMt, hMf, add_sub_add_left_eq_sub, hscale, hscale, ← mul_sub, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hflip y) (by norm_num)
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun γ _ => hT0 γ)
  · have hfilt : P.filter (fun γ => γ.length = s) = P :=
      Finset.filter_true_of_mem fun γ hγ => ballP_len G d σs hγ
    have hs_bd : ∑ γ ∈ P, ((d : ℝ)⁻¹) ^ s * ((d : ℝ) ^ s * T γ) ^ (2 : ℝ) ≤ C12' := by
      simpa only [hfilt] using hlev s
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hds : (0 : ℝ) < (d : ℝ) ^ s := pow_pos hd0 s
    have hrew : ∀ γ, ((d : ℝ)⁻¹) ^ s * ((d : ℝ) ^ s * T γ) ^ (2 : ℝ) = (d : ℝ) ^ s * T γ ^ 2 :=
      fun γ => by
        rw [Real.rpow_two, mul_pow, inv_pow]; field_simp
    simp only [hrew, ← Finset.mul_sum] at hs_bd
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hds, mul_comm]
    exact hs_bd

/-- Single-scale duality from (H12): `2^k ∑_y A_k(y)^2 ≤ C_dual * ∑_{j ∈ Jk} v_j^2`. -/
lemma l7_single_scale_dual {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (σs : SlotLabel G d)
    {lamLo C12 C12' Cw : ℝ} {C012 : ℕ} (hlo : 0 < lamLo) (hC12 : 0 ≤ C12) (hC12' : 0 ≤ C12')
    (hCw : 0 ≤ Cw)
    (hH12 : ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type) [DecidableEq Z]
      (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
      SCHeat.PinTree d lamLo S P lam → SCHeat.IsBalanced 1 S P → SCHeat.MultBound 1 P lab →
      ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
        (∀ y : Z, |SCHeat.predObs S P lab lam (Function.update τ y true) a0 w -
            SCHeat.predObs S P lab lam (Function.update τ y false) a0 w| ≤
          ∑ γ ∈ P.filter (fun γ => lab γ = y), C12 * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C012 γ) ∧
        (∀ k : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = k), ((d : ℝ)⁻¹) ^ k *
            ((d : ℝ) ^ k * (C12 * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C012 γ)) ^ (2 : ℝ) ≤ C12'))
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (k : ℕ) (Jk : Finset ι) (hs : 2 ≤ sD k)
    (hJk : ∀ j ∈ Jk, R.sc j = k ∧ 0 < R.wt j ∧ G.Adj (R.tl j) (R.hd j) ∧
      SCCutsPre.FullBall G d (R.hd j) (sD k) ∧ lam (R.hd j) ≠ 0 ∧
      0 ≤ phiA (lam (R.hd j) / lamc d) (d : ℝ)⁻¹ ∧ phiA (lam (R.hd j) / lamc d) (d : ℝ)⁻¹ ≤ 1)
    (hhead : ∀ z : V, ∑ j ∈ Jk.filter (fun j => R.hd j = z), R.wt j ≤ Cw * (1 / 2 : ℝ) ^ k)
    (v : ι → ℝ) (σ : V → Bool) :
    (2 : ℝ) ^ k * ∑ y : V,
        (∑ j ∈ Jk, v j * Real.sqrt (R.wt j) *
          SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD k)) y σ) ^ 2 ≤
      (8 * C12' * Cw) * ∑ j ∈ Jk, v j ^ 2 := by
  set s := sD k
  set μ := SCProb.hcMu G lam
  set A : V → ℝ := fun y =>
    ∑ j ∈ Jk, v j * Real.sqrt (R.wt j) *
      SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ with hA
  -- Step 1: bound `∑ j ∈ Jk, w_j * (∑ y, |Δ_y M_j| * |u y|)^2` for any `u : V → ℝ`
  have hop : ∀ u : V → ℝ,
      ∑ j ∈ Jk, R.wt j * (∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| *
        |u y|) ^ 2 ≤ (8 * C12' * Cw) * (1 / 2 : ℝ) ^ k * ∑ y : V, u y ^ 2 := by
    intro u
    have hrow : ∀ j ∈ Jk,
        (∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |u y|) ^ 2 ≤
          4 * C12' * ((d : ℝ)⁻¹) ^ s * ∑ y ∈ sphere G (R.hd j) s, u y ^ 2 := by
      intro j hj
      obtain ⟨-, -, hadj, hball, hz, hc0, hc1⟩ := hJk j hj
      obtain ⟨T, hT0, hTflip, hTsq⟩ :=
        l7_flipDiff_Mproj_bound G hd σs hlo hC12 hC12' hH12 hlam hs hadj hball hz hc0 hc1 σ
      set Pj := ballP G d σs lam (R.hd j) s
      set labj := walkFrom G d σs (R.hd j)
      have h1 : ∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |u y| ≤
          2 * ∑ γ ∈ Pj, T γ * |u (labj γ)| := by
        calc ∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |u y|
            ≤ ∑ y : V, (2 * ∑ γ ∈ Pj.filter (fun γ => labj γ = y), T γ) * |u y| :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hTflip y) (abs_nonneg _)
          _ = 2 * ∑ y : V, ∑ γ ∈ Pj.filter (fun γ => labj γ = y), T γ * |u (labj γ)| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_assoc, Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2]
          _ = 2 * ∑ γ ∈ Pj, T γ * |u (labj γ)| := by
              rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
      have hcs : (∑ γ ∈ Pj, T γ * |u (labj γ)|) ^ 2 ≤
          (∑ γ ∈ Pj, T γ ^ 2) * ∑ γ ∈ Pj, u (labj γ) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Pj T (fun γ => |u (labj γ)|)
        simpa only [sq_abs] using this
      have himg : ∑ γ ∈ Pj, u (labj γ) ^ 2 ≤ ∑ y ∈ sphere G (R.hd j) s, u y ^ 2 := by
        have hinj : Set.InjOn labj (Pj : Set _) := fun x hx y hy h =>
          ball_lab_injOn G d σs hball (mem_union_right _ hx) (mem_union_right _ hy) h
        rw [← Finset.sum_image (f := fun y => u y ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (ball_P_sub_sphere G d σs)
          fun _ _ _ => sq_nonneg _
      have hsq1 : (∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |u y|) ^ 2 ≤
          4 * (∑ γ ∈ Pj, T γ * |u (labj γ)|) ^ 2 := by
        have h := pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1 2
        linarith [show (2 * ∑ γ ∈ Pj, T γ * |u (labj γ)|) ^ 2 =
          4 * (∑ γ ∈ Pj, T γ * |u (labj γ)|) ^ 2 by ring]
      have hsq2 : (∑ γ ∈ Pj, T γ ^ 2) * ∑ γ ∈ Pj, u (labj γ) ^ 2 ≤
          C12' * ((d : ℝ)⁻¹) ^ s * ∑ y ∈ sphere G (R.hd j) s, u y ^ 2 :=
        mul_le_mul hTsq himg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      linarith
    calc ∑ j ∈ Jk, R.wt j *
          (∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |u y|) ^ 2
        ≤ ∑ j ∈ Jk, R.wt j * (4 * C12' * ((d : ℝ)⁻¹) ^ s * ∑ y ∈ sphere G (R.hd j) s, u y ^ 2) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj) (hJk j hj).2.1.le
      _ = 4 * C12' * ∑ y : V, u y ^ 2 *
            ∑ j ∈ Jk, (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0) := by
          have e1 : ∀ j ∈ Jk, R.wt j * (4 * C12' * ((d : ℝ)⁻¹) ^ s * ∑ y ∈ sphere G (R.hd j) s, u y ^ 2) =
              4 * C12' * ∑ y : V, u y ^ 2 *
                (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0) := fun j _ => by
            have hite : ∀ y : V, u y ^ 2 * (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0) =
                if y ∈ sphere G (R.hd j) s then u y ^ 2 * (R.wt j * ((d : ℝ)⁻¹) ^ s) else 0 := fun y => by
              split_ifs <;> ring
            simp_rw [hite, ← Finset.sum_filter]
            have hf : (univ : Finset V).filter (fun y => y ∈ sphere G (R.hd j) s) =
                sphere G (R.hd j) s := by ext y; simp
            rw [hf, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ 4 * C12' * ∑ y : V, u y ^ 2 * (2 * Cw * (1 / 2 : ℝ) ^ k) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (s := Jk) (t := univ) (g := R.hd) (fun _ _ => mem_univ _)]
          calc ∑ z : V, ∑ j ∈ Jk.filter (fun j => R.hd j = z),
                (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0)
              ≤ ∑ z : V, (Cw * (1 / 2 : ℝ) ^ k) * greenLen G d s y z := by
                refine Finset.sum_le_sum fun z _ => ?_
                by_cases hys : y ∈ sphere G z s
                · obtain ⟨p, hp, hpy⟩ := mem_image.1 hys
                  obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
                  have hg : ((d : ℝ)⁻¹) ^ s ≤ greenLen G d s y z := by
                    rw [SCTransport.vb_greenLen_symm]
                    have h := l7_inv_pow_le_greenLen_of_pfrom G d hpf hpy
                    rwa [show p.length - 1 = s by omega] at h
                  have hrew : ∑ j ∈ Jk.filter (fun j => R.hd j = z),
                      (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0) =
                      (∑ j ∈ Jk.filter (fun j => R.hd j = z), R.wt j) * ((d : ℝ)⁻¹) ^ s := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [(mem_filter.1 hj).2, if_pos hys]
                  rw [hrew]
                  exact mul_le_mul (hhead z) hg (by positivity) (by positivity)
                · have hz0 : ∑ j ∈ Jk.filter (fun j => R.hd j = z),
                      (if y ∈ sphere G (R.hd j) s then R.wt j * ((d : ℝ)⁻¹) ^ s else 0) = 0 :=
                    Finset.sum_eq_zero fun j hj => by rw [(mem_filter.1 hj).2, if_neg hys]
                  rw [hz0]
                  exact mul_nonneg (by positivity) (SCPos0.greenLen_nonneg G d s y z)
            _ = Cw * (1 / 2 : ℝ) ^ k * ∑ z : V, greenLen G d s y z := by rw [← Finset.mul_sum]
            _ ≤ Cw * (1 / 2 : ℝ) ^ k * 2 :=
                mul_le_mul_of_nonneg_left (l7_rowsum_greenLen G hd hdeg s y) (by positivity)
            _ = 2 * Cw * (1 / 2 : ℝ) ^ k := by ring
      _ = (8 * C12' * Cw) * (1 / 2 : ℝ) ^ k * ∑ y : V, u y ^ 2 := by
          rw [← Finset.sum_mul]; ring
  -- Step 2: duality at `u = A`
  set S_A := ∑ y : V, A y ^ 2 with hSA
  have hSA0 : 0 ≤ S_A := Finset.sum_nonneg fun y _ => sq_nonneg _
  rcases hSA0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hid : S_A = ∑ j ∈ Jk, v j * Real.sqrt (R.wt j) *
        ∑ y : V, SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ * A y := by
      simp only [hSA, sq, hA, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hcs1 : S_A ^ 2 ≤ (∑ j ∈ Jk, v j ^ 2) *
        ∑ j ∈ Jk, R.wt j *
          (∑ y : V, |SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ| * |A y|) ^ 2 := by
      rw [hid]
      simp_rw [mul_assoc]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Jk v
        (fun j => Real.sqrt (R.wt j) *
          ∑ y : V, SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) s) y σ * A y)
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [mul_pow, Real.sq_sqrt (hJk j hj).2.1.le]
      refine mul_le_mul_of_nonneg_left ?_ (hJk j hj).2.1.le
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => by rw [abs_mul])) 2
    have hcs2 : S_A ^ 2 ≤ (∑ j ∈ Jk, v j ^ 2) * ((8 * C12' * Cw) * (1 / 2 : ℝ) ^ k * S_A) :=
      hcs1.trans (mul_le_mul_of_nonneg_left (hop A) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hdiv : S_A ≤ (8 * C12' * Cw) * (1 / 2 : ℝ) ^ k * ∑ j ∈ Jk, v j ^ 2 := by
      nlinarith
    have h2k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * S_A
        ≤ (2 : ℝ) ^ k * ((8 * C12' * Cw) * (1 / 2 : ℝ) ^ k * ∑ j ∈ Jk, v j ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (8 * C12' * Cw) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ∑ j ∈ Jk, v j ^ 2 := by ring
      _ = (8 * C12' * Cw) * ∑ j ∈ Jk, v j ^ 2 := by rw [h2k, mul_one]

/-- Off-shell flips leave `Mproj` unchanged (`flipDiff μ M_j y σ = 0`). -/
lemma l7_flipDiff_Mproj_zero_off_sphere {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (lam : V → ℝ) (a z : V) (s : ℕ) (y : V)
    (hy : y ∉ sphere G z s) (σ : V → Bool) :
    SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam a z s) y σ = 0 := by
  unfold SCCutsPre.flipDiff
  split_ifs
  · have hEq : Mproj G d lam a z s (Function.update σ y true) =
        Mproj G d lam a z s (Function.update σ y false) := by
      unfold Mproj SCCutsPre.condE
      have hiff : ∀ τ : V → Bool, (∀ u ∈ sphere G z s, τ u = Function.update σ y true u) ↔
          (∀ u ∈ sphere G z s, τ u = Function.update σ y false u) := fun τ =>
        forall₂_congr fun u hu => by
          have hne : u ≠ y := fun h => hy (h ▸ hu)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
      simp only [hiff]
    rw [hEq, sub_self]
  · rfl

/-- Multi-scale gradient decomposition and weighted Cauchy–Schwarz at `y`. -/
lemma l7_flipDiff_g_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (lam : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (J : Finset ι) (v : ι → ℝ) (y : V) (σ : V → Bool) :
    let g := fun τ => ∑ j ∈ J, v j * Real.sqrt (R.wt j) *
      Mproj G d lam (R.tl j) (R.hd j) (sD (R.sc j)) τ
    let Ty := (J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j)))).image R.sc
    let A := fun k => ∑ j ∈ J.filter (fun j => R.sc j = k),
      v j * Real.sqrt (R.wt j) *
        SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD k)) y σ
    (Ty = ∅ → SCCutsPre.flipDiff (SCProb.hcMu G lam) g y σ = 0) ∧
    (∀ hTy : Ty.Nonempty,
      SCCutsPre.flipDiff (SCProb.hcMu G lam) g y σ ^ 2 ≤
        2 * ((2 : ℝ) ^ (Ty.min' hTy))⁻¹ * ∑ k ∈ Ty, (2 : ℝ) ^ k * A k ^ 2) := by
  intro g Ty A
  have hlin : SCCutsPre.flipDiff (SCProb.hcMu G lam) g y σ =
      ∑ j ∈ J, v j * Real.sqrt (R.wt j) *
        SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD (R.sc j))) y σ := by
    unfold SCCutsPre.flipDiff
    split_ifs
    · simp only [g, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  have hsum_Ty : SCCutsPre.flipDiff (SCProb.hcMu G lam) g y σ = ∑ k ∈ Ty, A k := by
    rw [hlin]
    have hfilt : ∑ j ∈ J, v j * Real.sqrt (R.wt j) *
          SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD (R.sc j))) y σ =
        ∑ j ∈ J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j))),
          v j * Real.sqrt (R.wt j) *
            SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD (R.sc j))) y σ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_).symm
      have hy : y ∉ sphere G (R.hd j) (sD (R.sc j)) := fun h => hnot (mem_filter.2 ⟨hj, h⟩)
      rw [l7_flipDiff_Mproj_zero_off_sphere G d lam _ _ _ y hy σ, mul_zero]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := Ty) (g := R.sc) (fun j hj => mem_image_of_mem _ hj)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : (J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j)))).filter (fun j => R.sc j = k) ⊆
        J.filter (fun j => R.sc j = k) := fun j hj => by
      simp only [mem_filter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
    calc ∑ j ∈ (J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j)))).filter (fun j => R.sc j = k),
          v j * Real.sqrt (R.wt j) *
            SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD (R.sc j))) y σ
        = ∑ j ∈ (J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j)))).filter (fun j => R.sc j = k),
          v j * Real.sqrt (R.wt j) *
            SCCutsPre.flipDiff (SCProb.hcMu G lam) (Mproj G d lam (R.tl j) (R.hd j) (sD k)) y σ :=
          Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
      _ = A k := Finset.sum_subset hsub fun j hj hnot => by
          have hk : R.sc j = k := (mem_filter.1 hj).2
          have hy : y ∉ sphere G (R.hd j) (sD k) := fun h =>
            hnot (mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hj).1, hk ▸ h⟩, hk⟩)
          rw [l7_flipDiff_Mproj_zero_off_sphere G d lam _ _ _ y hy σ, mul_zero]
  refine ⟨fun h0 => by rw [hsum_Ty, h0, Finset.sum_empty], fun hTy => ?_⟩
  rw [hsum_Ty]
  have hcs : (∑ k ∈ Ty, A k) ^ 2 ≤ (∑ k ∈ Ty, ((2 : ℝ) ^ k)⁻¹) * ∑ k ∈ Ty, (2 : ℝ) ^ k * A k ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ty (fun _ _ => by positivity)
      (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
      (fun k _ => le_of_eq (by
        have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
        field_simp))
  set ks := Ty.min' hTy
  have hgeo : ∑ k ∈ Ty, ((2 : ℝ) ^ k)⁻¹ ≤ 2 * ((2 : ℝ) ^ ks)⁻¹ := by
    have hinj : Set.InjOn (fun k : ℕ => k - ks) (Ty : Set ℕ) := fun a ha b hb h => by
      have ha' : ks ≤ a := Ty.min'_le a ha
      have hb' : ks ≤ b := Ty.min'_le b hb
      dsimp only at h; omega
    have he : ∑ k ∈ Ty, ((2 : ℝ) ^ k)⁻¹ =
        ((2 : ℝ) ^ ks)⁻¹ * ∑ m ∈ Ty.image (fun k => k - ks), (1 / 2 : ℝ) ^ m := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : ks ≤ k := Ty.min'_le k hk
      rw [one_div, inv_pow, ← mul_inv, ← pow_add, Nat.add_sub_of_le hle]
    rw [he]
    have h1 := l7_geom_sum_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (Ty.image (fun k => k - ks))
    have : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [this] at h1
    nlinarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ks)]
  exact hcs.trans (mul_le_mul_of_nonneg_right hgeo (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (sq_nonneg _)))

/-! ## Section 6: Volume / `Vfun` decay bound and Half (2) assembly -/

/-- Uniform bound on `W(k, y) = ∑_{i ∈ Jk} ∑_{u ∈ S_i, lab u = y} w_i d^{-|u|}`. -/
lemma l7_W_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (σs : SlotLabel G d)
    {lam : V → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    {Cs k : ℕ} {Cw : ℝ} (hCw : 0 ≤ Cw) (hs1 : 1 ≤ sD k) (hs_up : sD k ≤ 3 * 2 ^ k + Cs)
    (Jk : Finset ι)
    (hJk : ∀ i ∈ Jk, 0 ≤ R.wt i ∧ SCCutsPre.FullBall G d (R.hd i) (sD k))
    (hhead : ∀ z : V, ∑ i ∈ Jk.filter (fun i => R.hd i = z), R.wt i ≤ Cw * (1 / 2 : ℝ) ^ k)
    (y : V) :
    ∑ i ∈ Jk, ∑ u ∈ (ballS G d σs lam (R.hd i) (sD k)).filter (fun u => walkFrom G d σs (R.hd i) u = y),
      R.wt i * ((d : ℝ)⁻¹) ^ u.length ≤ 2 * (3 + (Cs : ℝ)) * Cw := by
  set s := sD k
  -- bound inner sum by `∑ l ∈ range s, R.wt i * greenLen G d l y (R.hd i)`
  have hinner : ∀ i ∈ Jk,
      ∑ u ∈ (ballS G d σs lam (R.hd i) s).filter (fun u => walkFrom G d σs (R.hd i) u = y),
        R.wt i * ((d : ℝ)⁻¹) ^ u.length ≤
      ∑ l ∈ range s, R.wt i * greenLen G d l y (R.hd i) := by
    intro i hi
    set A := (ballS G d σs lam (R.hd i) s).filter (fun u => walkFrom G d σs (R.hd i) u = y)
    rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := range s) (g := List.length)
      (fun u hu => mem_range.2 (ballS_len G d σs hs1 (mem_filter.1 hu).1))]
    refine Finset.sum_le_sum fun l _ => ?_
    set Al := A.filter (fun u => u.length = l)
    rcases Al.eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
    · rw [h0, Finset.sum_empty]
      exact mul_nonneg (hJk i hi).1 (SCPos0.greenLen_nonneg G d l y (R.hd i))
    · have hsing : Al = {u₀} := by
        ext u
        simp only [mem_singleton]
        constructor
        · intro hu
          have h1 := mem_filter.1 (mem_filter.1 hu).1
          have h2 := mem_filter.1 (mem_filter.1 hu₀).1
          exact ball_lab_injOn G d σs (hJk i hi).2 (mem_union_left _ h1.1) (mem_union_left _ h2.1)
            (h1.2.trans h2.2.symm)
        · rintro rfl; exact hu₀
      rw [hsing, Finset.sum_singleton]
      have hu0_S : u₀ ∈ ballS G d σs lam (R.hd i) s := (mem_filter.1 (mem_filter.1 hu₀).1).1
      have hu0_y : walkFrom G d σs (R.hd i) u₀ = y := (mem_filter.1 (mem_filter.1 hu₀).1).2
      have hu0_l : u₀.length = l := (mem_filter.1 hu₀).2
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu0_S
      obtain ⟨hpf, -, -⟩ := mem_filter.1 hp
      have hpy : p.getLastD (R.hd i) = y := by
        rw [← walkFrom_pathWord G d σs p (R.hd i) (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2, hu0_y]
      have hpl : p.length - 1 = l := by rw [← pathWord_length G d σs p]; exact hu0_l
      rw [hu0_l]
      refine mul_le_mul_of_nonneg_left ?_ (hJk i hi).1
      rw [SCTransport.vb_greenLen_symm]
      have hg := l7_inv_pow_le_greenLen_of_pfrom G d hpf hpy
      rwa [hpl] at hg
  calc ∑ i ∈ Jk, ∑ u ∈ (ballS G d σs lam (R.hd i) s).filter
          (fun u => walkFrom G d σs (R.hd i) u = y), R.wt i * ((d : ℝ)⁻¹) ^ u.length
      ≤ ∑ i ∈ Jk, ∑ l ∈ range s, R.wt i * greenLen G d l y (R.hd i) := Finset.sum_le_sum hinner
    _ = ∑ l ∈ range s, ∑ i ∈ Jk, R.wt i * greenLen G d l y (R.hd i) := Finset.sum_comm
    _ ≤ ∑ l ∈ range s, 2 * Cw * (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (s := Jk) (t := univ) (g := R.hd) (fun _ _ => mem_univ _)]
        calc ∑ z : V, ∑ i ∈ Jk.filter (fun i => R.hd i = z), R.wt i * greenLen G d l y (R.hd i)
            = ∑ z : V, (∑ i ∈ Jk.filter (fun i => R.hd i = z), R.wt i) * greenLen G d l y z := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
          _ ≤ ∑ z : V, (Cw * (1 / 2 : ℝ) ^ k) * greenLen G d l y z :=
              Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right (hhead z) (SCPos0.greenLen_nonneg G d l y z)
          _ = Cw * (1 / 2 : ℝ) ^ k * ∑ z : V, greenLen G d l y z := by rw [← Finset.mul_sum]
          _ ≤ Cw * (1 / 2 : ℝ) ^ k * 2 :=
              mul_le_mul_of_nonneg_left (l7_rowsum_greenLen G hd hdeg l y) (by positivity)
          _ = 2 * Cw * (1 / 2 : ℝ) ^ k := by ring
    _ = (s : ℝ) * (2 * Cw * (1 / 2 : ℝ) ^ k) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((3 + (Cs : ℝ)) * (2 : ℝ) ^ k) * (2 * Cw * (1 / 2 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ) := by exact_mod_cast hs_up
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
    _ = 2 * (3 + (Cs : ℝ)) * Cw := by
        have h2k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc ((3 + (Cs : ℝ)) * (2 : ℝ) ^ k) * (2 * Cw * (1 / 2 : ℝ) ^ k)
            = 2 * (3 + (Cs : ℝ)) * Cw * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
          _ = 2 * (3 + (Cs : ℝ)) * Cw := by rw [h2k, mul_one]

/-- Part I level bound: every level `l` of `ballS` satisfies `|level_l| * d^{-l} ≤ 2`. -/
lemma l7_part1_level_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (σs : SlotLabel G d)
    {lam : V → ℝ} {z : V} {s l : ℕ} (hball : SCCutsPre.FullBall G d z s)
    (A : Finset (List (Fin (d + 1)))) (hA : ∀ u ∈ A, u ∈ ballS G d σs lam z s ∧ u.length = l) :
    (A.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ 2 := by
  have hinj : Set.InjOn (walkFrom G d σs z) (A : Set _) := fun x hx y hy h =>
    ball_lab_injOn G d σs hball (mem_union_left _ (hA x hx).1) (mem_union_left _ (hA y hy).1) h
  calc (A.card : ℝ) * ((d : ℝ)⁻¹) ^ l
      = ∑ _u ∈ A, ((d : ℝ)⁻¹) ^ l := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A, greenLen G d l z (walkFrom G d σs z u) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨huS, hul⟩ := hA u hu
        obtain ⟨p, hp, rfl⟩ := mem_image.1 huS
        obtain ⟨hpf, -, -⟩ := mem_filter.1 hp
        have hpl : p.length - 1 = l := by rw [← pathWord_length G d σs p]; exact hul
        have hpy := walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2
        have hg := l7_inv_pow_le_greenLen_of_pfrom G d hpf hpy.symm
        rwa [hpl] at hg
    _ = ∑ y ∈ A.image (walkFrom G d σs z), greenLen G d l z y :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ y : V, greenLen G d l z y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun y _ _ => SCPos0.greenLen_nonneg G d l z y
    _ ≤ 2 := l7_rowsum_greenLen G hd hdeg l z

/-- Part II level bound: vertices in `ballS` hit by much smaller shells have exponentially small
level mass `≤ C_v^4 ((4 + Cs) 2^k)^{10} d^{-2^k / (20 c₀)}`. -/
lemma l7_part2_level_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σs : SlotLabel G d)
    {Cs B : ℕ} {K C₂ c₀ Cv CF : ℝ} (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) (hCv : 1 ≤ Cv) (hCF : 0 ≤ CF)
    {h W : V → ℝ} {A_set : Finset V} {lam : V → ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (hQ4 : LgQ4 G d K C₂ c₀ B h W A_set R)
    (hV_pos : ∀ x, 0 < SCTransport.Vfun G d h W x)
    (hV_G : ∀ (j : ℕ) (x : V), ∑ w, greenLen G d j x w * SCTransport.Vfun G d h W w ≤
      Cv * (1 + (j : ℝ)) ^ 5 * SCTransport.Vfun G d h W x)
    (hV_adj : ∀ x w, G.Adj x w → SCTransport.Vfun G d h W x ≤ Cv * SCTransport.Vfun G d h W w)
    (hfloor : ∀ (k : ℕ) (z : V),
      0 < SCTransport.q4Maj G d c₀ B h W (SCTransport.srcSet G d c₀ h W A_set k) k z →
      (d : ℝ) ^ (-(CF * (2 : ℝ) ^ k)) ≤ SCTransport.Vfun G d h W z)
    (hgeom : ∀ j, 0 < R.wt j → sD (R.sc j) ≤ 3 * 2 ^ R.sc j + Cs)
    {i : ι} (hwi : 0 < R.wt i) (hball : SCCutsPre.FullBall G d (R.hd i) (sD (R.sc i)))
    {l : ℕ} (hl : l < sD (R.sc i))
    (A2 : Finset (List (Fin (d + 1))))
    (hA2 : ∀ u ∈ A2, u ∈ ballS G d σs lam (R.hd i) (sD (R.sc i)) ∧ u.length = l ∧
      ∃ j : ι, 0 < R.wt j ∧ walkFrom G d σs (R.hd i) u ∈ sphere G (R.hd j) (sD (R.sc j)) ∧
        max 1 (20 * c₀ * (3 + (Cs : ℝ) + CF + 1)) * (2 : ℝ) ^ R.sc j < (2 : ℝ) ^ R.sc i) :
    (A2.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤
      Cv ^ 4 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ R.sc i) ^ 10 *
        (d : ℝ) ^ (-((2 : ℝ) ^ R.sc i) / (20 * c₀)) := by
  set k := R.sc i
  set z := R.hd i
  set M0 : ℝ := max 1 (20 * c₀ * (3 + (Cs : ℝ) + CF + 1))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hCv0 : 0 < Cv := by linarith
  have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hL_bound : 1 + (l : ℝ) ≤ (4 + (Cs : ℝ)) * (2 : ℝ) ^ k := by
    have h1 : (l : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ) := by
      have hsk : sD k ≤ 3 * 2 ^ k + Cs := hgeom i hwi
      exact_mod_cast (by omega : l ≤ 3 * 2 ^ k + Cs)
    nlinarith
  -- Step 1: upper bound on `V(z)`
  have hq4_pos : ∀ j : ι, 0 < R.wt j →
      0 < SCTransport.q4Maj G d c₀ B h W
        (SCTransport.retSet G d K c₀ h W A_set (R.sc j)) (R.sc j) (R.org j) := by
    intro j hwj
    have hsum : R.wt j ≤ ∑ j' ∈ univ.filter (fun j' => R.org j' = R.org j ∧ R.sc j' = R.sc j), R.wt j' :=
      Finset.single_le_sum (fun j' _ => (hQ4.1 j').1) (mem_filter.2 ⟨mem_univ j, rfl, rfl⟩)
    have hle := hsum.trans (hQ4.2 (R.sc j) (R.org j))
    have hpos : 0 < C₂ * SCTransport.q4Maj G d c₀ B h W
        (SCTransport.retSet G d K c₀ h W A_set (R.sc j)) (R.sc j) (R.org j) := lt_of_lt_of_le hwj hle
    by_contra hle0; push Not at hle0
    have : C₂ * SCTransport.q4Maj G d c₀ B h W
        (SCTransport.retSet G d K c₀ h W A_set (R.sc j)) (R.sc j) (R.org j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC₂ hle0
    linarith
  have hVz : SCTransport.Vfun G d h W z ≤ Cv * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) := by
    have hqi := hq4_pos i hwi
    have hind : SCTransport.Vfun G d h W (R.org i) ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) := by
      by_contra hnot
      unfold SCTransport.q4Maj at hqi
      rw [if_neg hnot, mul_zero, zero_mul] at hqi
      exact lt_irrefl 0 hqi
    have hcmp : SCTransport.Vfun G d h W z ≤ Cv * SCTransport.Vfun G d h W (R.org i) := by
      rcases (hQ4.1 i).2 with heq | hadj
      · rw [show z = R.org i from heq]
        exact le_mul_of_one_le_left (hV_pos _).le hCv
      · exact hV_adj z (R.org i) hadj.symm
    exact hcmp.trans (mul_le_mul_of_nonneg_left hind hCv0.le)
  -- Step 2: lower bound on `V(lab u)` for every `u ∈ A2`
  have hVu : ∀ u ∈ A2,
      (Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5)⁻¹ * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) ≤
        SCTransport.Vfun G d h W (walkFrom G d σs z u) := by
    intro u hu
    obtain ⟨-, -, j, hwj, hysph, hRlt⟩ := hA2 u hu
    set y := walkFrom G d σs z u
    set kj := R.sc j
    set sj := sD kj
    have h2kj1 : (1 : ℝ) ≤ (2 : ℝ) ^ kj := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hRlt1 : (2 : ℝ) ^ kj < (2 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ M0 := le_max_left _ _
      nlinarith
    -- `V(org j) ≥ d^{-CF 2^{kj}}` via `q4_floor`
    have hqj_src : 0 < SCTransport.q4Maj G d c₀ B h W
        (SCTransport.srcSet G d c₀ h W A_set kj) kj (R.org j) := by
      refine lt_of_lt_of_le (hq4_pos j hwj) ?_
      unfold SCTransport.q4Maj
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => SCPos0.greenLen_nonneg G d _ _ _
    have hVorg : (d : ℝ) ^ (-(CF * (2 : ℝ) ^ kj)) ≤ SCTransport.Vfun G d h W (R.org j) :=
      hfloor kj (R.org j) hqj_src
    have hVhd : SCTransport.Vfun G d h W (R.org j) ≤ Cv * SCTransport.Vfun G d h W (R.hd j) := by
      rcases (hQ4.1 j).2 with heq | hadj
      · rw [heq]; exact le_mul_of_one_le_left (hV_pos _).le hCv
      · exact hV_adj (R.org j) (R.hd j) hadj
    -- `d^{-sj} V(hd j) ≤ Cv (1 + sj)^5 V(y)` via `v_bundle`
    obtain ⟨p, hp, hpy⟩ := mem_image.1 hysph
    obtain ⟨hpf, hplen⟩ := mem_filter.1 hp
    have hgy : ((d : ℝ)⁻¹) ^ sj ≤ greenLen G d sj y (R.hd j) := by
      rw [SCTransport.vb_greenLen_symm]
      have h := l7_inv_pow_le_greenLen_of_pfrom G d hpf hpy
      rwa [show p.length - 1 = sj by omega] at h
    have hGbd : ((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j) ≤
        Cv * (1 + (sj : ℝ)) ^ 5 * SCTransport.Vfun G d h W y := by
      calc ((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j)
          ≤ greenLen G d sj y (R.hd j) * SCTransport.Vfun G d h W (R.hd j) :=
            mul_le_mul_of_nonneg_right hgy (hV_pos _).le
        _ ≤ ∑ w, greenLen G d sj y w * SCTransport.Vfun G d h W w :=
            Finset.single_le_sum (fun w _ => mul_nonneg (SCPos0.greenLen_nonneg G d sj y w) (hV_pos w).le)
              (mem_univ _)
        _ ≤ Cv * (1 + (sj : ℝ)) ^ 5 * SCTransport.Vfun G d h W y := hV_G sj y
    have hsj_le : (sj : ℝ) ≤ (3 + (Cs : ℝ)) * (2 : ℝ) ^ kj := by
      have h1 : (sj : ℝ) ≤ 3 * (2 : ℝ) ^ kj + (Cs : ℝ) := by exact_mod_cast hgeom j hwj
      nlinarith
    have h1sj : 1 + (sj : ℝ) ≤ (4 + (Cs : ℝ)) * (2 : ℝ) ^ k := by nlinarith
    have hexp_le : (sj : ℝ) + CF * (2 : ℝ) ^ kj ≤ (2 : ℝ) ^ k / (20 * c₀) := by
      have hM : 20 * c₀ * (3 + (Cs : ℝ) + CF + 1) ≤ M0 := le_max_right _ _
      have h1 : (sj : ℝ) + CF * (2 : ℝ) ^ kj ≤ (3 + (Cs : ℝ) + CF + 1) * (2 : ℝ) ^ kj := by nlinarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * c₀)]
      nlinarith
    have hd_cmp : (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) ≤
        (d : ℝ) ^ (-((sj : ℝ) + CF * (2 : ℝ) ^ kj)) := by
      refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
      rw [neg_div]; linarith
    have hd_split : (d : ℝ) ^ (-((sj : ℝ) + CF * (2 : ℝ) ^ kj)) =
        ((d : ℝ)⁻¹) ^ sj * (d : ℝ) ^ (-(CF * (2 : ℝ) ^ kj)) := by
      rw [neg_add, Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
    have hcomb : (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) ≤
        Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W y := by
      have h1 : (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) ≤
          Cv * (((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j)) := by
        calc (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))
            ≤ ((d : ℝ)⁻¹) ^ sj * (d : ℝ) ^ (-(CF * (2 : ℝ) ^ kj)) := hd_split ▸ hd_cmp
          _ ≤ ((d : ℝ)⁻¹) ^ sj * (Cv * SCTransport.Vfun G d h W (R.hd j)) :=
              mul_le_mul_of_nonneg_left (hVorg.trans hVhd) (by positivity)
          _ = Cv * (((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j)) := by ring
      have h2 : Cv * (((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j)) ≤
          Cv ^ 2 * (1 + (sj : ℝ)) ^ 5 * SCTransport.Vfun G d h W y := by
        calc Cv * (((d : ℝ)⁻¹) ^ sj * SCTransport.Vfun G d h W (R.hd j))
            ≤ Cv * (Cv * (1 + (sj : ℝ)) ^ 5 * SCTransport.Vfun G d h W y) :=
              mul_le_mul_of_nonneg_left hGbd hCv0.le
          _ = Cv ^ 2 * (1 + (sj : ℝ)) ^ 5 * SCTransport.Vfun G d h W y := by ring
      have h3 : (1 + (sj : ℝ)) ^ 5 ≤ ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1sj 5
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (by positivity)) (hV_pos y).le))
    have hden_pos : 0 < Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 := by positivity
    rw [inv_mul_le_iff₀ hden_pos]
    exact hcomb
  -- Step 3: sum `greenLen G d l z (lab u) * V(lab u)` over `u ∈ A2`
  have hinj : Set.InjOn (walkFrom G d σs z) (A2 : Set _) := fun x hx y hy h =>
    ball_lab_injOn G d σs hball (mem_union_left _ (hA2 x hx).1) (mem_union_left _ (hA2 y hy).1) h
  set Lbd : ℝ := (Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5)⁻¹ *
    (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))
  have hLbd_pos : 0 < Lbd := mul_pos (inv_pos.2 (by positivity)) (Real.rpow_pos_of_pos hd0 _)
  have hsum_le : (A2.card : ℝ) * ((d : ℝ)⁻¹) ^ l * Lbd ≤
      Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) := by
    calc (A2.card : ℝ) * ((d : ℝ)⁻¹) ^ l * Lbd
        = ∑ _u ∈ A2, ((d : ℝ)⁻¹) ^ l * Lbd := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ u ∈ A2, greenLen G d l z (walkFrom G d σs z u) *
            SCTransport.Vfun G d h W (walkFrom G d σs z u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨huS, hul, -⟩ := hA2 u hu
          obtain ⟨p, hp, rfl⟩ := mem_image.1 huS
          obtain ⟨hpf, -, -⟩ := mem_filter.1 hp
          have hpl : p.length - 1 = l := by rw [← pathWord_length G d σs p]; exact hul
          have hpy := walkFrom_pathWord G d σs p z (mem_pfrom.1 hpf).1 (mem_pfrom.1 hpf).2.2
          have hg : ((d : ℝ)⁻¹) ^ l ≤ greenLen G d l z (walkFrom G d σs z (pathWord G d σs p)) := by
            have := l7_inv_pow_le_greenLen_of_pfrom G d hpf hpy.symm; rwa [hpl] at this
          exact mul_le_mul hg (hVu _ hu) hLbd_pos.le (SCPos0.greenLen_nonneg G d l z _)
      _ = ∑ y ∈ A2.image (walkFrom G d σs z), greenLen G d l z y * SCTransport.Vfun G d h W y :=
          (Finset.sum_image (f := fun y => greenLen G d l z y * SCTransport.Vfun G d h W y) hinj).symm
      _ ≤ ∑ y : V, greenLen G d l z y * SCTransport.Vfun G d h W y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => mul_nonneg (SCPos0.greenLen_nonneg G d l z y) (hV_pos y).le
      _ ≤ Cv * (1 + (l : ℝ)) ^ 5 * SCTransport.Vfun G d h W z := hV_G l z
      _ ≤ Cv * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 *
            (Cv * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_bound 5) hCv0.le)
            hVz (hV_pos z).le (by positivity)
      _ = Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) := by
          ring
  -- Divide by `Lbd`
  have hrpow_div : (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) =
      (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) := by
    rw [← Real.rpow_add hd0]; congr 1; ring
  have hRHS : Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) =
      (Cv ^ 4 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 10 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))) * Lbd := by
    simp only [Lbd, hrpow_div]
    have hden_ne : (Cv ^ 2 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 5) ≠ 0 := by positivity
    field_simp
  rw [hRHS] at hsum_le
  exact le_of_mul_le_mul_right hsum_le hLbd_pos

/-- Elementary polynomial-vs-exponential bound: `x^11 * exp(-α x) ≤ (22/α)^11 * exp(-(α/2) x)`. -/
lemma l7_pow11_exp_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x ^ 11 * Real.exp (-(α * x)) ≤ (22 / α) ^ 11 * Real.exp (-(α / 2 * x)) := by
  have h1 : (α / 22 * x) ≤ Real.exp (α / 22 * x) := by
    have := Real.add_one_le_exp (α / 22 * x); linarith
  have h11 : (α / 22 * x) ^ 11 ≤ Real.exp (α / 2 * x) := by
    calc (α / 22 * x) ^ 11 ≤ Real.exp (α / 22 * x) ^ 11 := pow_le_pow_left₀ (by positivity) h1 11
      _ = Real.exp ((11 : ℕ) * (α / 22 * x)) := (Real.exp_natCast_mul 11 _).symm
      _ = Real.exp (α / 2 * x) := by congr 1; push_cast; ring
  have hx11 : x ^ 11 ≤ (22 / α) ^ 11 * Real.exp (α / 2 * x) := by
    rw [mul_pow] at h11
    have hne : (α / 22) ^ 11 ≠ 0 := by positivity
    have hinv : (22 / α) ^ 11 * (α / 22) ^ 11 = 1 := by
      rw [← mul_pow]; field_simp
    calc x ^ 11 = (22 / α) ^ 11 * ((α / 22) ^ 11 * x ^ 11) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (22 / α) ^ 11 * Real.exp (α / 2 * x) :=
          mul_le_mul_of_nonneg_left h11 (by positivity)
  calc x ^ 11 * Real.exp (-(α * x))
      ≤ ((22 / α) ^ 11 * Real.exp (α / 2 * x)) * Real.exp (-(α * x)) :=
        mul_le_mul_of_nonneg_right hx11 (Real.exp_pos _).le
    _ = (22 / α) ^ 11 * (Real.exp (α / 2 * x) * Real.exp (-(α * x))) := by ring
    _ = (22 / α) ^ 11 * Real.exp (-(α / 2 * x)) := by rw [← Real.exp_add]; congr 2; ring

/-- **Half (2) (heat half of [L7]):** `∑ i ∈ J, w_i * (E_ν Y_i - E_ν M_i)^2 ≤ C_H * ∑ i, v_i^2`. -/
lemma l7_heat_half {d : ℕ} (hd : 2 ≤ d)
    (lamLo κ Cbias : ℝ) (Cs : ℕ) (hlo : 0 < lamLo) (hκ : 0 < κ) (hCb : 0 ≤ Cbias)
    (B : ℕ) (K C₂ Ch c₀ : ℝ) (Cov Nov m : ℕ) (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hCh : 0 ≤ Ch)
    (hc₀ : 0 < c₀) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ (k₀ : ℕ), Cs + 2 ≤ k₀ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h W : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → (∀ x, 0 ≤ W x) →
        ∀ (P : List V) (lam : V → ℝ), SCCutsPre.LamOK d lamLo lam →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ),
          LgHyp G d lamLo κ Cbias Cs K C₂ c₀ B Cov Nov m h W P lam R sD →
          ∀ (ω : ℝ) (v : ι → ℝ),
            let J := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i ∧ 0 < R.wt i)
            let g := fun σ => ∑ i ∈ J, v i * Real.sqrt (R.wt i) *
              Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ
            ∑ i ∈ J, R.wt i *
              (SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g) (Yobs d lam (R.tl i) (R.hd i)) -
               SCPositive.expect (SCProb.tilt (SCProb.hcMu G lam) g)
                 (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2 ≤
              CH * ∑ i, v i ^ 2 := by
  obtain ⟨ρ1, hρ1, HH1⟩ := SCHeat.heat_H1 hd hlo
  obtain ⟨CH1, hCH1, HH1b⟩ := HH1 ρ1 (by linarith) le_rfl
  obtain ⟨ρ12, hρ12, HH12⟩ := SCHeat.heat_H12 hd hlo
  obtain ⟨C012, C12, C12', hC12, hC12', HH12b⟩ := HH12 2 le_rfl hρ12.le 1 le_rfl 1
  obtain ⟨Cq4, hCq4, Hq4⟩ := SCTransport.q4_bounded hd B
  obtain ⟨Cv, hCv, Hv⟩ := SCTransport.v_bundle_node hd Ch
  obtain ⟨CF, hCF, Hfl⟩ := SCTransport.q4_floor hd Ch B hc₀
  set b : ℝ := ρ1
  have hb2 : 2 < b := hρ1
  set ε : ℝ := 1 - 2 / b
  have hε0 : 0 < ε := by simp only [ε]; rw [sub_pos, div_lt_one (by linarith)]; exact hb2
  have hε1 : ε ≤ 1 := by simp only [ε]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < b)]
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  set Cw : ℝ := ((d : ℝ) + 2) * C₂ * Cq4 * K
  have hCw0 : 0 ≤ Cw := by positivity
  set CW : ℝ := 2 * (3 + (Cs : ℝ)) * Cw
  have hCW0 : 0 ≤ CW := by positivity
  set Cdual : ℝ := 8 * C12' * Cw
  have hCdual0 : 0 ≤ Cdual := by positivity
  set M0 : ℝ := max 1 (20 * c₀ * (3 + (Cs : ℝ) + CF + 1))
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set α : ℝ := ε * Real.log (d : ℝ) / (20 * c₀)
  have hα0 : 0 < α := div_pos (mul_pos hε0 (Real.log_pos hd1)) (by positivity)
  set r : ℝ := Real.exp (-(α / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set C2pref : ℝ := (3 + (Cs : ℝ)) * (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε * (22 / α) ^ 11
  have hC2pref0 : 0 ≤ C2pref := by positivity
  set K1 : ℝ := 4 * (3 + (Cs : ℝ)) * M0 * CW
  have hK1_nn : 0 ≤ K1 := by positivity
  set K2 : ℝ := C2pref * CW / (1 - r)
  have hK2_nn : 0 ≤ K2 := div_nonneg (mul_nonneg hC2pref0 hCW0) (by linarith only [hr1])
  set CH : ℝ := 8 * CH1 ^ (2 / b) * (2 * (K1 + K2)) * Cdual
  have hCH0 : 0 ≤ CH := by
    have : 0 ≤ CH1 ^ (2 / b) := Real.rpow_nonneg hCH1 _
    positivity
  refine ⟨CH, hCH0, fun k₀ hk₀ V _ _ G _ hdeg h W hh hGh hW P lam hlam ι _ _ R sD hH ω v => ?_⟩
  intro J g
  obtain ⟨σs⟩ := Walks.exists_slotLabel G d hdeg
  have hlam0 : ∀ x, 0 ≤ lam x := l7_lam_nonneg hlo hlam
  obtain ⟨hVbd, hVG, hVadj, -⟩ := Hv V G hdeg h hh hGh W hW
  have hVpos : ∀ x, 0 < SCTransport.Vfun G d h W x := fun x => (hVbd x).1
  have hq4b : ∀ (k : ℕ) (z : V),
      SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W (SCTransport.setA G P) k) k z ≤
        Cq4 * K * (1 / 2 : ℝ) ^ k :=
    fun k z => Hq4 V G hdeg K c₀ h W (SCTransport.setA G P) k z hK.le
  set μ := SCProb.hcMu G lam
  set ν := SCProb.tilt μ g
  have hν0 : ∀ σ, 0 ≤ ν σ := (l7_tilt_props G hlam0 g).2.1
  -- Properties of rows in `J`
  have hJ_props : ∀ i ∈ J, 2 ≤ sD (R.sc i) ∧ sD (R.sc i) ≤ 3 * 2 ^ R.sc i + Cs ∧
      G.Adj (R.tl i) (R.hd i) ∧ SCCutsPre.FullBall G d (R.hd i) (sD (R.sc i)) ∧
      lam (R.hd i) ≠ 0 ∧ 0 ≤ phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ∧
      phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ≤ 1 := by
    intro i hi
    have hk_ge : k₀ ≤ R.sc i := (mem_filter.1 hi).2.2.1
    have hwi : 0 < R.wt i := (mem_filter.1 hi).2.2.2
    obtain ⟨hadj, hs1, hlow, hup, hball6⟩ := hH.2.1 i hwi
    have h2k : Cs + 2 ≤ 2 ^ R.sc i := by
      have : R.sc i < 2 ^ R.sc i := Nat.lt_two_pow_self
      omega
    have hs2 : 2 ≤ sD (R.sc i) := by omega
    have hball : SCCutsPre.FullBall G d (R.hd i) (sD (R.sc i)) :=
      ⟨fun γ hγ hl => hball6.1 γ hγ (by omega),
       fun γ hγ γ' hγ' h1 h2 he => hball6.2 γ hγ γ' hγ' (by omega) (by omega) he⟩
    have hcrit := (hH.2.2.1 i hwi).1.1
    have hlamz_pos : 0 < lam (R.hd i) := by
      rcases hcrit with heq | ⟨-, h1, -⟩
      · rw [heq]; exact lamc_pos hd
      · linarith
    have hlamz_le : lam (R.hd i) ≤ lamc d := by
      rcases hcrit with heq | ⟨-, -, h2⟩
      · rw [heq]
      · exact h2
    have hα0 : 0 < lam (R.hd i) / lamc d := div_pos hlamz_pos (lamc_pos hd)
    have hα1 : lam (R.hd i) / lamc d ≤ 1 := (div_le_one (lamc_pos hd)).2 hlamz_le
    obtain ⟨hc0, hc1⟩ := l7_phiA_mem hd hα0 hα1
    exact ⟨hs2, hup, hadj, hball, hlamz_pos.ne', hc0, hc1⟩
  -- Define `Ty y` (scales of shells hitting `y`), `Kset` (all active scales in `J`)
  let Ty : V → Finset ℕ := fun y =>
    (J.filter (fun j => y ∈ sphere G (R.hd j) (sD (R.sc j)))).image R.sc
  set Kset : Finset ℕ := J.image R.sc
  let Jk : ℕ → Finset ι := fun k => J.filter (fun j => R.sc j = k)
  let A : ℕ → (V → Bool) → V → ℝ := fun k σ y =>
    ∑ j ∈ Jk k, v j * Real.sqrt (R.wt j) *
      SCCutsPre.flipDiff μ (Mproj G d lam (R.tl j) (R.hd j) (sD k)) y σ
  -- Predicates for Part I and Part II at scale `k`
  let P1 : ℕ → V → Prop := fun k y =>
    ∃ h : (Ty y).Nonempty, (2 : ℝ) ^ k ≤ M0 * (2 : ℝ) ^ ((Ty y).min' h)
  let P2 : ℕ → V → Prop := fun k y =>
    ∃ h : (Ty y).Nonempty, M0 * (2 : ℝ) ^ ((Ty y).min' h) < (2 : ℝ) ^ k
  -- Level bounds `B1 k`, `B2 k`
  let B1 : ℕ → ℝ := fun k => 2 * (3 + (Cs : ℝ)) * (2 : ℝ) ^ k
  let B2 : ℕ → ℝ := fun k => C2pref * r ^ k
  have hB1_nn : ∀ k, 0 ≤ B1 k := fun k => by positivity
  have hB2_nn : ∀ k, 0 ≤ B2 k := fun k => mul_nonneg hC2pref0 (pow_nonneg hr0 k)
  -- Per-row bound from `l7_expect_sub_Mproj_sq`
  have hrow_H10 : ∀ i ∈ J,
      (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2 ≤
      8 * CH1 ^ (2 / b) *
        (B1 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
            (fun u => P1 (R.sc i) (walkFrom G d σs (R.hd i) u)),
            ((d : ℝ)⁻¹) ^ u.length *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2) +
         B2 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
            (fun u => P2 (R.sc i) (walkFrom G d σs (R.hd i) u)),
            ((d : ℝ)⁻¹) ^ u.length *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2)) := by
    intro i hi
    obtain ⟨hs2, hup, hadj, hball, hz, hc0, hc1⟩ := hJ_props i hi
    set k := R.sc i
    set s := sD k
    have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hs_real : (s : ℝ) ≤ (3 + (Cs : ℝ)) * (2 : ℝ) ^ k := by
      have hupR : (s : ℝ) ≤ 3 * (2 : ℝ) ^ k + (Cs : ℝ) := by exact_mod_cast hup
      have hCs0 : (0 : ℝ) ≤ Cs := Nat.cast_nonneg Cs
      nlinarith only [hupR, h2k1, hCs0]
    refine l7_expect_sub_Mproj_sq G hd σs hlo hb2 hCH1 HH1b hlam hs2 hadj hball hz hc0 hc1 g
      (P1 k) (P2 k) ?_ (hB1_nn k) (hB2_nn k) ?_ ?_
    · -- off `P1 k ∪ P2 k`, `Ty y = ∅`, so `flipDiff μ g y τ = 0`
      intro y hp1 hp2 τ
      have hTy0 : Ty y = ∅ := by
        by_contra hne
        have hne' : (Ty y).Nonempty := Finset.nonempty_iff_ne_empty.2 hne
        rcases le_or_gt ((2 : ℝ) ^ k) (M0 * (2 : ℝ) ^ ((Ty y).min' hne')) with hle | hgt
        · exact hp1 ⟨hne', hle⟩
        · exact hp2 ⟨hne', hgt⟩
      exact (l7_flipDiff_g_sq_le G d lam R sD J v y τ).1 hTy0
    · -- `B1 k` bound
      calc ∑ l ∈ range s, ((((ballS G d σs lam (R.hd i) s).filter
              (fun u => P1 k (walkFrom G d σs (R.hd i) u) ∧ u.length = l)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l) ^ (1 - 2 / b)
          ≤ ∑ _l ∈ range s, (2 : ℝ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have hle2 := l7_part1_level_bound G hd hdeg σs hball
              ((ballS G d σs lam (R.hd i) s).filter
                (fun u => P1 k (walkFrom G d σs (R.hd i) u) ∧ u.length = l))
              (fun u hu => ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2.2⟩)
            calc (((_ : Finset _).card : ℝ) * ((d : ℝ)⁻¹) ^ l) ^ ε
                ≤ (2 : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hle2 hε0.le
              _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
              _ = 2 := Real.rpow_one 2
        _ = (s : ℝ) * 2 := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ B1 k := by dsimp only [B1]; nlinarith only [hs_real]
    · -- `B2 k` bound
      have hwi : 0 < R.wt i := (mem_filter.1 hi).2.2.2
      have hlev2 : ∀ l ∈ range s,
          ((((ballS G d σs lam (R.hd i) s).filter
              (fun u => P2 k (walkFrom G d σs (R.hd i) u) ∧ u.length = l)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l) ^ (1 - 2 / b) ≤
          (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε * ((2 : ℝ) ^ k) ^ 10 *
            Real.exp (-(α * (2 : ℝ) ^ k)) := by
        intro l hl
        have hlt : l < s := mem_range.1 hl
        have hA2_bd := l7_part2_level_bound G hd σs hC₂ hc₀ hCv hCF R sD hH.1 hVpos hVG hVadj
          (fun k' z' hq => Hfl V G hdeg h hh hGh W hW (SCTransport.setA G P) k' z' hq)
          (fun j hwj => (hH.2.1 j hwj).2.2.2.1) hwi hball hlt
          ((ballS G d σs lam (R.hd i) s).filter
            (fun u => P2 k (walkFrom G d σs (R.hd i) u) ∧ u.length = l))
          (fun u hu => by
            obtain ⟨huS, ⟨hTy, hMlt⟩, hul⟩ := mem_filter.1 hu
            have hmin_mem : (Ty (walkFrom G d σs (R.hd i) u)).min' hTy ∈
                Ty (walkFrom G d σs (R.hd i) u) := Finset.min'_mem _ hTy
            obtain ⟨j, hj, hjk⟩ := mem_image.1 hmin_mem
            obtain ⟨hjJ, hysph⟩ := mem_filter.1 hj
            exact ⟨huS, hul, j, (mem_filter.1 hjJ).2.2.2, hysph, hjk.symm ▸ hMlt⟩)
        have hrew : Cv ^ 4 * ((4 + (Cs : ℝ)) * (2 : ℝ) ^ k) ^ 10 *
            (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) =
            (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) * ((2 : ℝ) ^ k) ^ 10 *
              (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀)) := by ring
        rw [hrew] at hA2_bd
        have hr1 : (((_ : Finset _).card : ℝ) * ((d : ℝ)⁻¹) ^ l) ^ ε ≤
            ((Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) * ((2 : ℝ) ^ k) ^ 10 *
              (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))) ^ ε :=
          Real.rpow_le_rpow (by positivity) hA2_bd hε0.le
        rw [Real.mul_rpow (x := (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) * ((2 : ℝ) ^ k) ^ 10)
            (y := (d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))) (by positivity) (Real.rpow_nonneg hd0.le _),
          Real.mul_rpow (x := Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) (y := ((2 : ℝ) ^ k) ^ 10)
            (by positivity) (by positivity)] at hr1
        have hpow10 : (((2 : ℝ) ^ k) ^ 10) ^ ε ≤ ((2 : ℝ) ^ k) ^ 10 := by
          calc (((2 : ℝ) ^ k) ^ 10) ^ ε ≤ (((2 : ℝ) ^ k) ^ 10) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h2k1) hε1
            _ = ((2 : ℝ) ^ k) ^ 10 := Real.rpow_one _
        have hexp_d : ((d : ℝ) ^ (-((2 : ℝ) ^ k) / (20 * c₀))) ^ ε =
            Real.exp (-(α * (2 : ℝ) ^ k)) := by
          rw [← Real.rpow_mul hd0.le, Real.rpow_def_of_pos hd0]
          congr 1; simp only [α]; ring
        rw [hexp_d] at hr1
        have hbase_nn : 0 ≤ (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε :=
          Real.rpow_nonneg (by positivity) ε
        exact hr1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow10 hbase_nn) (Real.exp_pos _).le)
      calc ∑ l ∈ range s, ((((ballS G d σs lam (R.hd i) s).filter
              (fun u => P2 k (walkFrom G d σs (R.hd i) u) ∧ u.length = l)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l) ^ (1 - 2 / b)
          ≤ ∑ _l ∈ range s, (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε * ((2 : ℝ) ^ k) ^ 10 *
              Real.exp (-(α * (2 : ℝ) ^ k)) := Finset.sum_le_sum hlev2
        _ = (s : ℝ) * ((Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε * ((2 : ℝ) ^ k) ^ 10 *
              Real.exp (-(α * (2 : ℝ) ^ k))) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ ((3 + (Cs : ℝ)) * (2 : ℝ) ^ k) * ((Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε *
              ((2 : ℝ) ^ k) ^ 10 * Real.exp (-(α * (2 : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_right hs_real (by positivity)
        _ = (3 + (Cs : ℝ)) * (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε *
              (((2 : ℝ) ^ k) ^ 11 * Real.exp (-(α * (2 : ℝ) ^ k))) := by ring
        _ ≤ (3 + (Cs : ℝ)) * (Cv ^ 4 * (4 + (Cs : ℝ)) ^ 10) ^ ε *
              ((22 / α) ^ 11 * Real.exp (-(α / 2 * (2 : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_left (l7_pow11_exp_le hα0 (by positivity)) (by positivity)
        _ = C2pref * Real.exp (-(α / 2 * (2 : ℝ) ^ k)) := by simp only [C2pref]; ring
        _ ≤ B2 k := by
            dsimp only [B2]
            refine mul_le_mul_of_nonneg_left ?_ hC2pref0
            simp only [r]
            rw [← Real.exp_nat_mul]
            have hkle : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
            exact Real.exp_le_exp.2 (by nlinarith only [hα0, hkle])
  -- Helper: head weight bound on `Jk k`
  have hhead_Jk : ∀ k z, ∑ j ∈ (Jk k).filter (fun j => R.hd j = z), R.wt j ≤ Cw * (1 / 2 : ℝ) ^ k := by
    intro k z
    have hsub : (Jk k).filter (fun j => R.hd j = z) ⊆ univ.filter (fun j => R.hd j = z ∧ R.sc j = k) := by
      intro j hj
      simp only [Jk, mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨hj.2, hj.1.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hH.1.1 j).1).trans
      (l7_head_wt_le G hdeg hC₂ hK.le hCq4 hH.1 hq4b k z)
  -- Step 2: sum `w_i * hrow_H10` over `i ∈ J` and group by scale `k` and site `y`
  have hW_k : ∀ k ∈ Kset, ∀ y : V,
      ∑ i ∈ Jk k, ∑ u ∈ (ballS G d σs lam (R.hd i) (sD k)).filter
          (fun u => walkFrom G d σs (R.hd i) u = y), R.wt i * ((d : ℝ)⁻¹) ^ u.length ≤ CW := by
    intro k hk y
    obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hk
    obtain ⟨hs2, hup, -⟩ := hJ_props i₀ hi₀
    exact l7_W_bound G hd hdeg σs R sD hCw0 (by omega) hup (Jk (R.sc i₀))
      (fun i hi => ⟨(hH.1.1 i).1, (hJ_props i (mem_filter.1 hi).1).2.2.2.1 |> fun hb => by
        rwa [(mem_filter.1 hi).2] at hb⟩)
      (hhead_Jk (R.sc i₀)) y
  -- Swap sums for Part I and Part II
  have hpart_swap : ∀ (Pr : ℕ → V → Prop) [∀ k, DecidablePred (Pr k)] (Br : ℕ → ℝ),
      (∀ k, 0 ≤ Br k) →
      ∑ i ∈ J, R.wt i * (Br (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
          (fun u => Pr (R.sc i) (walkFrom G d σs (R.hd i) u)),
          ((d : ℝ)⁻¹) ^ u.length *
            SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2)) ≤
      ∑ y : V, (∑ k ∈ Kset.filter (fun k => Pr k y), Br k * CW) *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) := by
    intro Pr _ Br hBr0
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := Kset) (g := R.sc)
      (fun i hi => mem_image_of_mem _ hi)]
    have hstep : ∀ k ∈ Kset,
        ∑ i ∈ Jk k, R.wt i * (Br (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
            (fun u => Pr (R.sc i) (walkFrom G d σs (R.hd i) u)),
            ((d : ℝ)⁻¹) ^ u.length *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2)) ≤
        ∑ y : V, (if Pr k y then Br k * CW else 0) *
          SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) := by
      intro k hk
      have heq_k : ∀ i ∈ Jk k,
          R.wt i * (Br (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
            (fun u => Pr (R.sc i) (walkFrom G d σs (R.hd i) u)),
            ((d : ℝ)⁻¹) ^ u.length *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2)) =
          Br k * ∑ y : V, (if Pr k y then
            (∑ u ∈ (ballS G d σs lam (R.hd i) (sD k)).filter
              (fun u => walkFrom G d σs (R.hd i) u = y), R.wt i * ((d : ℝ)⁻¹) ^ u.length) *
            SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) else 0) := by
        intro i hi
        have hki : R.sc i = k := (mem_filter.1 hi).2
        rw [hki]
        set Si := (ballS G d σs lam (R.hd i) (sD k)).filter (fun u => Pr k (walkFrom G d σs (R.hd i) u))
        rw [mul_left_comm, ← Finset.sum_fiberwise_of_maps_to (s := Si) (t := univ)
          (g := walkFrom G d σs (R.hd i)) (fun _ _ => mem_univ _), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hPy : Pr k y
        · rw [if_pos hPy]
          have hfeq : Si.filter (fun u => walkFrom G d σs (R.hd i) u = y) =
              (ballS G d σs lam (R.hd i) (sD k)).filter (fun u => walkFrom G d σs (R.hd i) u = y) := by
            ext u; simp only [Si, mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hPy⟩, h.2⟩⟩
          rw [hfeq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [(mem_filter.1 hu).2]; ring
        · rw [if_neg hPy]
          have hemp : Si.filter (fun u => walkFrom G d σs (R.hd i) u = y) = ∅ := by
            ext u; simp only [Si, mem_filter, notMem_empty, iff_false]
            rintro ⟨⟨-, hp⟩, he⟩; exact hPy (he ▸ hp)
          rw [hemp, Finset.sum_empty, mul_zero]
      rw [Finset.sum_congr rfl heq_k, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hPy : Pr k y
      · simp only [if_pos hPy, ← Finset.sum_mul]
        have hEx0 : 0 ≤ SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) :=
          Finset.sum_nonneg fun τ _ => mul_nonneg (hν0 τ) (sq_nonneg _)
        calc Br k * ((∑ i ∈ Jk k, ∑ u ∈ (ballS G d σs lam (R.hd i) (sD k)).filter
                (fun u => walkFrom G d σs (R.hd i) u = y), R.wt i * ((d : ℝ)⁻¹) ^ u.length) *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2))
            ≤ Br k * (CW * SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW_k k hk y) hEx0) (hBr0 k)
          _ = Br k * CW * SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) := by ring
      · simp [hPy]
    calc ∑ k ∈ Kset, ∑ i ∈ Jk k, R.wt i * (Br (R.sc i) * ∑ u ∈
            (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
              (fun u => Pr (R.sc i) (walkFrom G d σs (R.hd i) u)),
            ((d : ℝ)⁻¹) ^ u.length *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2))
        ≤ ∑ k ∈ Kset, ∑ y : V, (if Pr k y then Br k * CW else 0) *
            SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) :=
          Finset.sum_le_sum hstep
      _ = ∑ y : V, (∑ k ∈ Kset.filter (fun k => Pr k y), Br k * CW) *
            SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, Finset.sum_filter]
  -- Step 3: bound `∑ y, (M1 y + M2 y) * E_ν[(Δ_y g)^2]` via `l7_flipDiff_g_sq_le` + `l7_single_scale_dual`
  have hgrad_sum :
      ∑ y : V, ((∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW) +
          (∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW)) *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) ≤
      2 * (K1 + K2) * Cdual * ∑ i, v i ^ 2 := by
    have hy_bd : ∀ y : V,
        ((∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW) +
          (∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW)) *
        SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) ≤
        2 * (K1 + K2) * ∑ k ∈ Kset, (2 : ℝ) ^ k *
          SCPositive.expect ν (fun τ => A k τ y ^ 2) := by
      intro y
      rcases (Ty y).eq_empty_or_nonempty with hTy0 | hTy
      · have h0 : SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) = 0 :=
          Finset.sum_eq_zero fun τ _ => by
            dsimp only
            rw [(l7_flipDiff_g_sq_le G d lam R sD J v y τ).1 hTy0]; ring
        rw [h0, mul_zero]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun τ _ => mul_nonneg (hν0 τ) (sq_nonneg _)))
      · set ks := (Ty y).min' hTy
        have hks_pos : (0 : ℝ) < (2 : ℝ) ^ ks := by positivity
        have h1 : ∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW ≤ K1 * (2 : ℝ) ^ ks := by
          have hsum2 : ∑ k ∈ Kset.filter (fun k => P1 k y), (2 : ℝ) ^ k ≤ 2 * (M0 * (2 : ℝ) ^ ks) :=
            l7_geom_sum_two_pow (by positivity) _ fun k hk => by
              obtain ⟨hTy', hle⟩ := (mem_filter.1 hk).2
              exact hle
          calc ∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW
              = 2 * (3 + (Cs : ℝ)) * CW * ∑ k ∈ Kset.filter (fun k => P1 k y), (2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [B1]; ring
            _ ≤ 2 * (3 + (Cs : ℝ)) * CW * (2 * (M0 * (2 : ℝ) ^ ks)) :=
                mul_le_mul_of_nonneg_left hsum2 (by positivity)
            _ = K1 * (2 : ℝ) ^ ks := by simp only [K1]; ring
        have h2 : ∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW ≤ K2 * (2 : ℝ) ^ ks := by
          have hgeo := l7_geom_sum_lt_one hr0 hr1 (Kset.filter (fun k => P2 k y))
          have h1ks : (1 : ℝ) ≤ (2 : ℝ) ^ ks := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          calc ∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW
              = C2pref * CW * ∑ k ∈ Kset.filter (fun k => P2 k y), r ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [B2]; ring
            _ ≤ C2pref * CW * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ = K2 := by simp only [K2]; ring
            _ ≤ K2 * (2 : ℝ) ^ ks := le_mul_of_one_le_right hK2_nn h1ks
        have hEx_le : SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) ≤
            2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Kset, (2 : ℝ) ^ k *
              SCPositive.expect ν (fun τ => A k τ y ^ 2) := by
          have hTy_sub : Ty y ⊆ Kset := Finset.image_subset_image (Finset.filter_subset _ _)
          calc SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2)
              ≤ SCPositive.expect ν (fun τ =>
                  2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Ty y, (2 : ℝ) ^ k * A k τ y ^ 2) :=
                Finset.sum_le_sum fun τ _ =>
                  mul_le_mul_of_nonneg_left ((l7_flipDiff_g_sq_le G d lam R sD J v y τ).2 hTy) (hν0 τ)
            _ = 2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Ty y, (2 : ℝ) ^ k *
                  SCPositive.expect ν (fun τ => A k τ y ^ 2) := by
                unfold SCPositive.expect
                calc ∑ τ, ν τ * (2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Ty y, (2 : ℝ) ^ k * A k τ y ^ 2)
                    = ∑ τ, 2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Ty y, (2 : ℝ) ^ k * (ν τ * A k τ y ^ 2) :=
                      Finset.sum_congr rfl fun τ _ => by
                        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                        exact Finset.sum_congr rfl fun k _ => by ring
                  _ = 2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ τ, ∑ k ∈ Ty y, (2 : ℝ) ^ k * (ν τ * A k τ y ^ 2) :=
                      (Finset.mul_sum _ _ _).symm
                  _ = 2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Ty y, (2 : ℝ) ^ k * ∑ τ, ν τ * A k τ y ^ 2 := by
                      rw [Finset.sum_comm]
                      congr 1
                      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Kset, (2 : ℝ) ^ k *
                  SCPositive.expect ν (fun τ => A k τ y ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTy_sub
                  fun k _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun τ _ => mul_nonneg (hν0 τ) (sq_nonneg _))) (by positivity)
        have hEx0 : 0 ≤ SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) :=
          Finset.sum_nonneg fun τ _ => mul_nonneg (hν0 τ) (sq_nonneg _)
        have hK12 : 0 ≤ K1 + K2 := add_nonneg hK1_nn hK2_nn
        calc ((∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW) +
                (∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW)) *
              SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2)
            ≤ ((K1 + K2) * (2 : ℝ) ^ ks) *
                (2 * ((2 : ℝ) ^ ks)⁻¹ * ∑ k ∈ Kset, (2 : ℝ) ^ k *
                  SCPositive.expect ν (fun τ => A k τ y ^ 2)) :=
              mul_le_mul (by linarith) hEx_le hEx0 (by positivity)
          _ = 2 * (K1 + K2) * (((2 : ℝ) ^ ks) * ((2 : ℝ) ^ ks)⁻¹) *
                ∑ k ∈ Kset, (2 : ℝ) ^ k * SCPositive.expect ν (fun τ => A k τ y ^ 2) := by ring
          _ = 2 * (K1 + K2) * ∑ k ∈ Kset, (2 : ℝ) ^ k *
                SCPositive.expect ν (fun τ => A k τ y ^ 2) := by
              rw [mul_inv_cancel₀ hks_pos.ne', mul_one]
    calc ∑ y : V, ((∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW) +
            (∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW)) *
          SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2)
        ≤ ∑ y : V, 2 * (K1 + K2) * ∑ k ∈ Kset, (2 : ℝ) ^ k *
            SCPositive.expect ν (fun τ => A k τ y ^ 2) := Finset.sum_le_sum fun y _ => hy_bd y
      _ = 2 * (K1 + K2) * ∑ k ∈ Kset, SCPositive.expect ν (fun τ =>
            (2 : ℝ) ^ k * ∑ y : V, A k τ y ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold SCPositive.expect
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * (K1 + K2) * ∑ k ∈ Kset, Cdual * ∑ j ∈ Jk k, v j ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
          obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hk
          obtain ⟨hs2, -⟩ := hJ_props i₀ hi₀
          have hdual : ∀ τ, (2 : ℝ) ^ R.sc i₀ * ∑ y : V, A (R.sc i₀) τ y ^ 2 ≤
              Cdual * ∑ j ∈ Jk (R.sc i₀), v j ^ 2 := fun τ =>
            l7_single_scale_dual G hd hdeg σs hlo hC12 hC12' hCw0 HH12b hlam R sD (R.sc i₀)
              (Jk (R.sc i₀)) hs2
              (fun j hj => by
                have hjJ : j ∈ J := (mem_filter.1 hj).1
                have hjk : R.sc j = R.sc i₀ := (mem_filter.1 hj).2
                obtain ⟨-, -, hadj, hball, hz, hc0, hc1⟩ := hJ_props j hjJ
                rw [hjk] at hball
                exact ⟨hjk, (mem_filter.1 hjJ).2.2.2, hadj, hball, hz, hc0, hc1⟩)
              (hhead_Jk (R.sc i₀)) v τ
          calc SCPositive.expect ν (fun τ => (2 : ℝ) ^ R.sc i₀ * ∑ y : V, A (R.sc i₀) τ y ^ 2)
              ≤ SCPositive.expect ν (fun _ => Cdual * ∑ j ∈ Jk (R.sc i₀), v j ^ 2) :=
                Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hdual τ) (hν0 τ)
            _ = Cdual * ∑ j ∈ Jk (R.sc i₀), v j ^ 2 := by
                unfold SCPositive.expect
                rw [← Finset.sum_mul, (l7_tilt_props G hlam0 g).2.2.1, one_mul]
      _ = 2 * (K1 + K2) * Cdual * ∑ j ∈ J, v j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi)]
          ring
      _ ≤ 2 * (K1 + K2) * Cdual * ∑ i, v i ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _) (by positivity)
  -- Final assembly of Half (2)
  have hp1 := hpart_swap P1 B1 hB1_nn
  have hp2 := hpart_swap P2 B2 hB2_nn
  calc ∑ i ∈ J, R.wt i * (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
          SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2
      ≤ ∑ i ∈ J, R.wt i * (8 * CH1 ^ (2 / b) *
          (B1 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
              (fun u => P1 (R.sc i) (walkFrom G d σs (R.hd i) u)),
              ((d : ℝ)⁻¹) ^ u.length *
                SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2) +
           B2 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
              (fun u => P2 (R.sc i) (walkFrom G d σs (R.hd i) u)),
              ((d : ℝ)⁻¹) ^ u.length *
                SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2))) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow_H10 i hi) (hH.1.1 i).1
    _ = 8 * CH1 ^ (2 / b) *
          ((∑ i ∈ J, R.wt i * (B1 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
              (fun u => P1 (R.sc i) (walkFrom G d σs (R.hd i) u)),
              ((d : ℝ)⁻¹) ^ u.length *
                SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2))) +
           (∑ i ∈ J, R.wt i * (B2 (R.sc i) * ∑ u ∈ (ballS G d σs lam (R.hd i) (sD (R.sc i))).filter
              (fun u => P2 (R.sc i) (walkFrom G d σs (R.hd i) u)),
              ((d : ℝ)⁻¹) ^ u.length *
                SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g (walkFrom G d σs (R.hd i) u) τ ^ 2)))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 8 * CH1 ^ (2 / b) *
          ∑ y : V, ((∑ k ∈ Kset.filter (fun k => P1 k y), B1 k * CW) +
            (∑ k ∈ Kset.filter (fun k => P2 k y), B2 k * CW)) *
          SCPositive.expect ν (fun τ => SCCutsPre.flipDiff μ g y τ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Real.rpow_nonneg hCH1 _))
        have hadd := add_le_add hp1 hp2
        refine hadd.trans (le_of_eq ?_)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 8 * CH1 ^ (2 / b) * (2 * (K1 + K2) * Cdual * ∑ i, v i ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_sum (mul_nonneg (by norm_num) (Real.rpow_nonneg hCH1 _))
    _ = CH * ∑ i, v i ^ 2 := by simp only [CH]; ring

end LgL7Aux

/-! ## Section 7: Final theorem `lg_l7_proof` (verbatim frozen type of `lg_l7`) -/

/-- **[L7]** (large.md §4; verbatim frozen statement of `SCLargeNodes.lg_l7`). -/
theorem lg_l7_proof {d : ℕ} (hd : 2 ≤ d) (hPot : SCPositive.PosPotStmt d)
    (hF6 : SCPositive.PosF6C2Stmt d) (hL2 : LgL2Stmt d) (hL4 : LgL4Stmt d) : LgL7Stmt d := by
  intro lamLo κ Cbias Cs hlo hκ hCb
  obtain ⟨ω₀, hω₀, HL4⟩ := hL4 κ hκ
  refine ⟨ω₀, hω₀, fun ω hω hω₀' B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀ => ?_⟩
  obtain ⟨k₁_L4, CL4, hCL4, HL4'⟩ := HL4 ω hω hω₀' Cs B K C₂ Ch c₀ m hK hC₂ hCh hc₀
  obtain ⟨cL2, CL2, hcL2, hCL2, HL2⟩ := hL2 lamLo hlo
  obtain ⟨Cq4, hCq4, Hq4⟩ := SCTransport.q4_bounded hd B
  obtain ⟨Cpz, Cpa, hCpz, hCpa, Hpos⟩ := LgL7Aux.l7_pos_part hd hPot hF6 K C₂ B hK hC₂
  obtain ⟨CH, hCH, Hheat⟩ := LgL7Aux.l7_heat_half hd lamLo κ Cbias Cs hlo hκ hCb B K C₂ Ch c₀
    Cov Nov m hK hC₂ hCh hc₀
  set C1a : ℝ := ((d : ℝ) + 2) * C₂ * Cq4 * K * (CL2 * Cbias) ^ 2 * CL4 / (1 - Real.exp (-κ))
  have h1r : 0 < 1 - Real.exp (-κ) := by linarith [Real.exp_lt_one_iff.2 (by linarith : -κ < 0)]
  have hC1a0 : 0 ≤ C1a := by positivity
  set CY : ℝ := max 1 (3 * (C1a + Cpz + Cpa))
  have hCY1 : 1 ≤ CY := le_max_left _ _
  have hCY0 : 0 < CY := by linarith
  set C : ℝ := max 1 (CY / 2 + CH / CY)
  refine ⟨max k₁_L4 (Cs + 2), C, by positivity,
    fun k₀ hk₀ V _ _ G _ hdeg h W hh hGh hW P lam hlam ι _ _ R sD hH v => ?_⟩
  have hkL4 : k₁_L4 ≤ k₀ := le_trans (le_max_left _ _) hk₀
  have hkCs : Cs + 2 ≤ k₀ := le_trans (le_max_right _ _) hk₀
  have hlam0 : ∀ x, 0 ≤ lam x := LgL7Aux.l7_lam_nonneg hlo hlam
  set J0 := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i)
  set J := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ k₀ ≤ R.sc i ∧ 0 < R.wt i)
  set g0 : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ J0, v i * Real.sqrt (R.wt i) * Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ
  set g : (V → Bool) → ℝ := fun σ =>
    ∑ i ∈ J, v i * Real.sqrt (R.wt i) * Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)) σ
  have hg_eq : g0 = g := by
    funext σ
    refine (Finset.sum_subset (fun i hi => by
      simp only [J0, J, mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
      fun i hi hnot => ?_).symm
    have hw0 : R.wt i = 0 := by
      have hge := (hH.1.1 i).1
      have hlt : ¬ 0 < R.wt i := fun h => hnot (mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.1,
        (mem_filter.1 hi).2.2, h⟩)
      linarith
    rw [hw0, Real.sqrt_zero, mul_zero, zero_mul]
  rw [hg_eq]
  set μ := SCProb.hcMu G lam
  set ν := SCProb.tilt μ g
  obtain ⟨-, hν0, hν1, hac, hlog_eq⟩ := LgL7Aux.l7_tilt_props G hlam0 g
  have hμ1 : ∑ σ, μ σ = 1 := hcMu_sum_one G hlam0
  -- Half (1): `∑ i ∈ J, w_i * (E_ν Y_i)^2 ≤ CY * (zL + KL)`
  have h1a := LgL7Aux.l7_mean_part hd hlo hκ hCb hK hC₂ hCL2 hCL4 hCq4 G hdeg h W hh P lam hlam
    R sD hH
    (fun a z hadj hc => (HL2 V G hdeg lam hlam a z 2 hadj le_rfl hc).1)
    (fun k hk => HL4' V G hdeg h W hh hGh hW P ι R sD hH.1 hH.2.1 hH.2.2.2.2 k (le_trans hkL4 hk))
    (fun k z => Hq4 V G hdeg K c₀ h W (SCTransport.setA G P) k z hK.le)
  have hJ_pos_hyp : ∀ i ∈ J, G.Adj (R.tl i) (R.hd i) ∧
      0 ≤ phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ∧
      phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ ≤ 1 := by
    intro i hi
    have hwi : 0 < R.wt i := (mem_filter.1 hi).2.2.2
    have hcrit := (hH.2.2.1 i hwi).1.1
    have hα0 : 0 < lam (R.hd i) / lamc d := by
      refine div_pos ?_ (lamc_pos hd)
      rcases hcrit with heq | ⟨-, h1, -⟩
      · rw [heq]; exact lamc_pos hd
      · linarith
    have hα1 : lam (R.hd i) / lamc d ≤ 1 := by
      refine (div_le_one (lamc_pos hd)).2 ?_
      rcases hcrit with heq | ⟨-, -, h2⟩
      · rw [heq]
      · exact h2
    exact ⟨(hH.2.1 i hwi).1, LgL7Aux.l7_phiA_mem hd hα0 hα1⟩
  obtain ⟨h1b, h1c⟩ := Hpos V G hdeg c₀ h W (SCTransport.setA G P) lam
    (LgL7Aux.l7_isSubcrit hd hlo hlam) ι R J hH.1 hJ_pos_hyp ν hν0 hν1 hac
  obtain ⟨hΘ0, hΘ_le, hzL1⟩ := LgL7Aux.l7_zL_bounds hd G hdeg K (fun x => (hh x).1) P
  have hkl0 : 0 ≤ SCProb.kl ν μ :=
    SCProb.kl_nonneg_of_le ν μ hν0 (hcMu_nonneg G hlam0) hac (by rw [hμ1, hν1])
  have hhalf1 : ∑ i ∈ J, R.wt i * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2 ≤
      CY * (zL G d K h P + SCProb.kl ν μ) := by
    have h3 : ∀ i ∈ J, SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2 ≤
        3 * (SCPositive.expect μ (Yobs d lam (R.tl i) (R.hd i)) ^ 2 +
          (phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
            SCPositive.expect ν (fun σ => centSpin G lam σ (R.tl i))) ^ 2 +
          SCPositive.expect ν (fun σ => centSpin G lam σ (R.hd i)) ^ 2) := fun i _ => by
      rw [LgL7Aux.l7_Yobs_expect_decomp G d lam (R.tl i) (R.hd i) hν1 hμ1]
      set x := SCPositive.expect μ (Yobs d lam (R.tl i) (R.hd i))
      set y := phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
        SCPositive.expect ν (fun σ => centSpin G lam σ (R.tl i))
      set z := SCPositive.expect ν (fun σ => centSpin G lam σ (R.hd i))
      nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]
    calc ∑ i ∈ J, R.wt i * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2
        ≤ ∑ i ∈ J, R.wt i * (3 * (SCPositive.expect μ (Yobs d lam (R.tl i) (R.hd i)) ^ 2 +
            (phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
              SCPositive.expect ν (fun σ => centSpin G lam σ (R.tl i))) ^ 2 +
            SCPositive.expect ν (fun σ => centSpin G lam σ (R.hd i)) ^ 2)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h3 i hi) (hH.1.1 i).1
      _ = 3 * ((∑ i ∈ J, R.wt i * SCPositive.expect μ (Yobs d lam (R.tl i) (R.hd i)) ^ 2) +
            (∑ i ∈ J, R.wt i * (phiA (lam (R.hd i) / lamc d) (d : ℝ)⁻¹ *
              SCPositive.expect ν (fun σ => centSpin G lam σ (R.tl i))) ^ 2) +
            (∑ i ∈ J, R.wt i * SCPositive.expect ν (fun σ => centSpin G lam σ (R.hd i)) ^ 2)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 3 * (C1a * zL G d K h P + Cpa * (SCTransport.thetaDy G d K (SCTransport.setA G P) +
            SCProb.kl ν μ) + Cpz * (SCTransport.thetaDy G d K (SCTransport.setA G P) +
            SCProb.kl ν μ)) := by linarith only [h1a, h1b, h1c]
      _ ≤ 3 * (C1a + Cpz + Cpa) * (zL G d K h P + SCProb.kl ν μ) := by
          nlinarith only [hC1a0, hCpz, hCpa, hΘ_le, hkl0]
      _ ≤ CY * (zL G d K h P + SCProb.kl ν μ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hzL1, hkl0])
  -- Half (2): `∑ i ∈ J, w_i * (E_ν Y_i - E_ν M_i)^2 ≤ CH * ∑ i, v_i^2`
  have hhalf2 : ∑ i ∈ J, R.wt i *
      (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2 ≤
      CH * ∑ i, v i ^ 2 :=
    Hheat k₀ hkCs V G hdeg h W hh hGh hW P lam hlam ι R sD hH ω v
  -- Combine Half (1) and Half (2) to bound `S_M = ∑ i ∈ J, w_i * (E_ν M_i)^2`
  set SM : ℝ := ∑ i ∈ J, R.wt i *
    SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))) ^ 2
  set V2 : ℝ := ∑ i, v i ^ 2
  have hSM : SM ≤ 2 * CY * (zL G d K h P + SCProb.kl ν μ) + 2 * CH * V2 := by
    have hpt : ∀ i ∈ J,
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))) ^ 2 ≤
        2 * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2 +
        2 * (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
          SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2 := fun i _ => by
      nlinarith only [sq_nonneg (2 * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))))]
    calc SM ≤ ∑ i ∈ J, R.wt i * (2 * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2 +
            2 * (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
              SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hH.1.1 i).1
      _ = 2 * (∑ i ∈ J, R.wt i * SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) ^ 2) +
          2 * (∑ i ∈ J, R.wt i * (SCPositive.expect ν (Yobs d lam (R.tl i) (R.hd i)) -
            SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * (CY * (zL G d K h P + SCProb.kl ν μ)) + 2 * (CH * V2) := by
          linarith only [hhalf1, hhalf2]
      _ = 2 * CY * (zL G d K h P + SCProb.kl ν μ) + 2 * CH * V2 := by ring
  -- Cauchy–Schwarz + AM-GM on `E_ν g`, then subtract `KL(ν ‖ μ)`
  have hEg : SCPositive.expect ν g ≤ CY / 2 * V2 + SM / (2 * CY) := by
    have hlin : SCPositive.expect ν g = ∑ i ∈ J, v i * (Real.sqrt (R.wt i) *
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) := by
      unfold SCPositive.expect
      simp_rw [g, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hlin]
    have hpt : ∀ i ∈ J, v i * (Real.sqrt (R.wt i) *
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))) ≤
        CY / 2 * v i ^ 2 + R.wt i *
          SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))) ^ 2 / (2 * CY) := by
      intro i hi
      set a := v i
      set b := Real.sqrt (R.wt i) *
        SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i)))
      have hb2 : b ^ 2 = R.wt i *
          SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))) ^ 2 := by
        simp only [b, mul_pow, Real.sq_sqrt (hH.1.1 i).1]
      rw [← hb2]
      have hsq : 0 ≤ (CY * a - b) ^ 2 := sq_nonneg _
      have h2CY : 0 < 2 * CY := by linarith only [hCY0]
      rw [show CY / 2 * a ^ 2 + b ^ 2 / (2 * CY) = (CY ^ 2 * a ^ 2 + b ^ 2) / (2 * CY) by
        field_simp]
      rw [le_div_iff₀ h2CY]
      nlinarith only [hsq]
    calc ∑ i ∈ J, v i * (Real.sqrt (R.wt i) *
            SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))))
        ≤ ∑ i ∈ J, (CY / 2 * v i ^ 2 + R.wt i *
            SCPositive.expect ν (Mproj G d lam (R.tl i) (R.hd i) (sD (R.sc i))) ^ 2 / (2 * CY)) :=
          Finset.sum_le_sum hpt
      _ = CY / 2 * (∑ i ∈ J, v i ^ 2) + SM / (2 * CY) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ CY / 2 * V2 + SM / (2 * CY) := by
          have hV_le : ∑ i ∈ J, v i ^ 2 ≤ V2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          have hCY2 : 0 ≤ CY / 2 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hV_le hCY2) le_rfl
  have hSM_div : SM / (2 * CY) ≤ zL G d K h P + SCProb.kl ν μ + CH / CY * V2 := by
    have h2CY : 0 < 2 * CY := by linarith only [hCY0]
    rw [div_le_iff₀ h2CY]
    have e : (zL G d K h P + SCProb.kl ν μ + CH / CY * V2) * (2 * CY) =
        2 * CY * (zL G d K h P + SCProb.kl ν μ) + 2 * CH * V2 := by field_simp
    linarith only [hSM, e]
  have hW_sum : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have hV2_nn : 0 ≤ V2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : CY / 2 + CH / CY ≤ C := le_max_right _ _
  rw [hlog_eq]
  nlinarith only [hEg, hSM_div, hW_sum, hV2_nn, hC1, hC2, hzL1]

end CritFPTAS.SCLarge
