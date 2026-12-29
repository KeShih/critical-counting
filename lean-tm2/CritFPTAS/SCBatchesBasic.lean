import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCTransportFinal

/-!
# SC-BATCHES (obligation `scbatches`): proved helpers, [HB-EXISTS] and the assembly of (P12)

Sorry-free. Contents:
* `hb_exists` : `HbExistsStmt d` — **PROVED** from the root theorem `SCHeat.heat_H1` (choice of the
  coefficients on every heat tree). This is the non-vacuity witness of `HBValid`.
* log-moment calculus on a finite probability space (`logMGF_mono_supp`, `logMGF_add_const`,
  `logMGF_add_half`, `logMGF_scale`) — adapted from `SCLarge.sum_mu_exp_pos`, `logE_mono`,
  `logE_add_half` (`SCLargeBasic.lean`, frozen v0 sha256 `7d008e03…`; not imported because SC-LARGE
  is in its v1 revision);
* `cutCharge_nonneg'`, `sop_nonneg'`, `Vc_nonneg'` — adapted from `SCCutsPre.N.cutCharge_nonneg`,
  `SCCutsPre.N.sop_nonneg` (`SCCutsPreN_p11_r_le_n.lean`);
* `avgPar_add`, `Lrow_small`;
* `p12_of_nodes` : the target `P12BatStmt d` from the nodes [DECOMP], [SMALL-R], [T41], [T42],
  [T43], [SUM-V], [COEF-FORM], [COEF-OMIT] — **PROVED** (the assembly of batches.md §4.3 last
  sentence: "This proves the quadratic log moment for the last terminal, and hence for `L_i` in
  (P12) by Hölder over the bounded number of terms").
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches

/-! ## [HB-EXISTS] (PROVED from `SCHeat.heat_H1`) -/

/-- **[HB-EXISTS]**: valid (H1) providers exist for every `b ∈ [2, ρ]` (`SCHeat.heat_H1` at the
alphabet `Fin (d+1)`, coefficients chosen on every heat tree). -/
theorem hb_exists {d : ℕ} (hd : 2 ≤ d) : HbExistsStmt d := by
  classical
  intro lamLo hlo
  obtain ⟨ρ, hρ, H⟩ := SCHeat.heat_H1 hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨C, hC, HC⟩ := H b hb hbρ
  refine ⟨C, hC, fun S lam a0 w =>
    if h : SCHeat.HeatTree d lamLo S lam ∧ |a0| + ∑ i, |w i| ≤ 1 then
      Classical.choose (HC (Fin (d + 1)) S lam h.1 a0 w h.2) else fun _ _ => 0, ?_⟩
  intro S lam hT a0 w hw
  have h : SCHeat.HeatTree d lamLo S lam ∧ |a0| + ∑ i, |w i| ≤ 1 := ⟨hT, hw⟩
  have hs := Classical.choose_spec (HC (Fin (d + 1)) S lam h.1 a0 w h.2)
  simp only [dif_pos h]
  exact hs

/-! ## Log-moment calculus (finite probability space) -/

section logE

variable {Ω : Type*} [Fintype Ω]

lemma sum_mu_exp_pos' {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) :
    0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset Ω), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      rcases mul_eq_zero.1 (hz ω hω) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    rw [hμ1] at this; exact one_ne_zero this

/-- Monotonicity of `log E e^F` in `F` on the support. -/
lemma logMGF_mono_supp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (sum_mu_exp_pos' hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← hp]; simp

/-- `log E e^{a+F} = a + log E e^F`. -/
lemma logMGF_add_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (a : ℝ)
    (F : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (a + F ω)) = a + Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  have e : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [Real.exp_add]; ring
  rw [e, Real.log_mul (Real.exp_pos a).ne' (sum_mu_exp_pos' hμ hμ1 F).ne', Real.log_exp]

/-- Cauchy–Schwarz for log-moments: `log E e^{F+F'} ≤ ½ log E e^{2F} + ½ log E e^{2F'}`. -/
lemma logMGF_add_half {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F F' : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + F' ω)) ≤
      (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F ω)) +
        (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F' ω)) := by
  have ha := sum_mu_exp_pos' hμ hμ1 (fun ω => 2 * F ω)
  have hb := sum_mu_exp_pos' hμ hμ1 (fun ω => 2 * F' ω)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun ω => Real.sqrt (μ ω) * Real.exp (F ω))
    (fun ω => Real.sqrt (μ ω) * Real.exp (F' ω))
  have e1 : ∀ ω, (Real.sqrt (μ ω) * Real.exp (F ω)) * (Real.sqrt (μ ω) * Real.exp (F' ω)) =
      μ ω * Real.exp (F ω + F' ω) := fun ω => by
    rw [Real.exp_add]
    have := Real.mul_self_sqrt (hμ ω)
    calc _ = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (Real.exp (F ω) * Real.exp (F' ω)) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (G' : Ω → ℝ) (ω : Ω), (Real.sqrt (μ ω) * Real.exp (G' ω)) ^ 2 =
      μ ω * Real.exp (2 * G' ω) := fun G' ω => by
    rw [mul_pow, Real.sq_sqrt (hμ ω), ← Real.exp_nat_mul]; norm_num
  simp only [e1, e2] at hcs
  have hpos := sum_mu_exp_pos' hμ hμ1 (fun ω => F ω + F' ω)
  have hl := Real.log_le_log hpos hcs
  rw [Real.log_mul (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hb.le] at hl
  linarith

/-- Monotonicity of `log E e^{cX}` in `c ≥ 0` for `X ≥ 0`. -/
lemma logMGF_scale {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) {c c' : ℝ} (hcc : c ≤ c') :
    Real.log (∑ ω, μ ω * Real.exp (c * X ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (c' * X ω)) :=
  logMGF_mono_supp hμ hμ1 fun ω _ => mul_le_mul_of_nonneg_right hcc (hX ω)

end logE

/-! ## Nonnegativity of `V` -/

section nonneg

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma sop_nonneg' {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : 0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

lemma cutCharge_nonneg' (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.cutCharge G d x := by
  unfold SCCutsPre.cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 := SCPos0.cycleSum_nonneg G d x
  have h3 : 0 ≤ SCGen.degDefect G d x := by
    unfold SCGen.degDefect
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
    linarith
  linarith

lemma Vc_nonneg' (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z)
    (x : V) : 0 ≤ SCCutsPre.Vc G d W x := by
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y :=
    fun y => add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg' G d hd hdeg y)
  have hV0 : 0 ≤ SCTransport.V0 G d (SCCutsPre.cutCharge G d) x :=
    le_min zero_le_one (sop_nonneg' G d hg x)
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact le_min zero_le_one (add_nonneg hV0 (sop_nonneg' G d hW x))

end nonneg

/-! ## Small facts about the definitions -/

lemma avgPar_add (c0 : ℝ) (K R : ℕ) (F₁ F₂ : RPar K (nbMax c0) → ℝ) :
    avgPar c0 K R (fun θ => F₁ θ + F₂ θ) = avgPar c0 K R F₁ + avgPar c0 K R F₂ := by
  unfold avgPar; rw [Finset.sum_add_distrib, mul_add]

section rows

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- For bounded scales the remainder is the whole row (`rowCoef = 0`). -/
lemma Lrow_small (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (c0 : ℝ) (K R0 : ℕ)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (h : Rsc G d c0 W x < R0) (σ : V → Bool) :
    Lrow G d sl P lam c0 K R0 W O a₀ x σ = SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ := by
  unfold Lrow rowCoef
  simp [h]

end rows

/-! ## The assembly of (P12) (PROVED from the nodes) -/

lemma sq3_le (u v w : ℝ) : (u + v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]

/-- **The target (P12) from the nodes** (batches.md §4.3, last sentence: "hence for `L_i` in (P12)
by Hölder over the bounded number of terms"; §4.1 for the deterministic terminals). -/
theorem p12_of_nodes {d : ℕ} (hd : 2 ≤ d) (hDec : DecompStmt d) (hSm : SmallRStmt d)
    (h41 : T41Stmt d) (h42 : T42Stmt d) (h43 : T43Stmt d) (hSV : SumVStmt d)
    (hCF : CoefFormStmt d) (hCO : CoefOmitStmt d) : P12BatStmt d := by
  intro lamLo Kth Cb mult hlo hKth hCb b CH hb hCH
  obtain ⟨c1, hc1, H41⟩ := h41 lamLo Cb hlo hCb
  obtain ⟨c2, hc2, H42⟩ := h42 lamLo Kth Cb mult hlo hKth hCb
  obtain ⟨c3, hc3, H43⟩ := h43 lamLo Kth Cb mult hlo hKth hCb
  obtain ⟨c4, hc4, HCF⟩ := hCF b CH lamLo Cb hb hCH hlo hCb
  obtain ⟨CV, hCV, HSV⟩ := hSV Kth mult hKth
  refine ⟨min (min (min c1 c2) (min c3 c4)) (1 / 2),
    lt_min (lt_min (lt_min hc1 hc2) (lt_min hc3 hc4)) (by norm_num), min_le_right _ _,
    fun c0 hc0 hc0s => ?_⟩
  have hc0' : c0 ≤ min (min c1 c2) (min c3 c4) := hc0s.trans (min_le_left _ _)
  have hc01 : c0 ≤ c1 := hc0'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc02 : c0 ≤ c2 := hc0'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc03 : c0 ≤ c3 := hc0'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc04 : c0 ≤ c4 := hc0'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc0h : c0 ≤ 1 / 2 := hc0s.trans (min_le_right _ _)
  obtain ⟨K0, H43K⟩ := H43 c0 hc0 hc03
  refine ⟨K0, fun K hK => ?_⟩
  obtain ⟨R1, H41R⟩ := H41 c0 hc0 hc01 K
  obtain ⟨R2, H42R⟩ := H42 c0 hc0 hc02 K
  obtain ⟨R3, H43R⟩ := H43K K hK
  obtain ⟨R4, HCFK0⟩ := HCF c0 hc0 hc04 K
  refine ⟨max R1 (max R2 (max R3 R4)), fun R0 hR0 => ?_⟩
  obtain ⟨CA, hCA, HA⟩ := H41R R0 ((le_max_left _ _).trans hR0)
  obtain ⟨Cj, cB, CB, hcB, hCB, HB⟩ :=
    H42R R0 (((le_max_left _ _).trans (le_max_right _ _)).trans hR0)
  obtain ⟨cC, CC, hcC, hCC, HC⟩ :=
    H43R R0 ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR0)
  obtain ⟨Cl, Cc, hCc, HCFK⟩ :=
    HCFK0 R0 ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR0)
  obtain ⟨CS, hCS, HS⟩ := hSm c0 R0 hc0
  set CAS : ℝ := max CA CS with hCASdef
  have hCAS : 0 ≤ CAS := le_max_of_le_left hCA
  set c : ℝ := min cB cC / 6 with hcdef
  have hc : 0 < c := by rw [hcdef]; exact div_pos (lt_min hcB hcC) (by norm_num)
  refine ⟨Cl, Cj, Cc, c, 3 * c * CAS ^ 2 * CV + CB / 2 + CC / 2, hCc, hc, by positivity, ?_⟩
  intro V _ _ G _ hdeg sl P hP Pth lam O W ι _ _ a x hset hret
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hset.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hμ0 := SCPositive.hcMu_nonneg G hlam
  have hμ1 := SCPositive.hcMu_sum_one G hlam
  refine ⟨fun σ hσ i => HCFK V G hdeg sl P hP lam O W (a i) (x i) (hset.row i) σ hσ (),
    fun i γ σ hσ => hCO b CH lamLo Cb c0 K R0 hlo V G hdeg sl P hP lam O W (a i) (x i)
      (hset.row i) γ σ hσ, ?_⟩
  -- the three parts of every row
  set R : ι → ℕ := fun i => Rsc G d c0 W (x i) with hRdef
  set FA : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then avgPar c0 K (R i) (fun θ =>
        termFail G d lam c0 W O (R i) θ (a i) (x i) σ + termRes G d lam c0 W O (R i) θ (a i) (x i) σ)
    else SCCutsPre.Yrow (SCProb.hcMu G lam) (a i) (x i) σ with hFA
  set FB : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then avgPar c0 K (R i) (fun θ => termOne G d lam c0 W O (R i) θ (a i) (x i) σ)
    else 0 with hFB
  set FC : ι → (V → Bool) → ℝ := fun i σ =>
    if R0 ≤ R i then avgPar c0 K (R i) (fun θ => termFin G d lam c0 W O (R i) θ (a i) (x i) σ)
    else 0 with hFC
  have hsplit : ∀ i σ, 0 < SCProb.hcMu G lam σ →
      Lrow G d sl P lam c0 K R0 W O (a i) (x i) σ = FA i σ + FB i σ + FC i σ := by
    intro i σ hσ
    by_cases h : R0 ≤ R i
    · have e := hDec b CH lamLo Cb c0 K R0 hlo hc0 hc0h V G hdeg sl P hP lam O W (a i) (x i)
        (hset.row i) h σ hσ
      simp only [hFA, hFB, hFC, if_pos h]
      rw [e]
      simp only [hRdef]
      rw [avgPar_add, avgPar_add, avgPar_add]
    · have h' : Rsc G d c0 W (x i) < R0 := lt_of_not_ge h
      simp only [hFA, hFB, hFC, if_neg h, add_zero]
      exact Lrow_small G d sl P lam c0 K R0 W O (a i) (x i) h' σ
  have hA : ∀ i σ, 0 < SCProb.hcMu G lam σ →
      FA i σ ^ 2 ≤ CAS ^ 2 * SCCutsPre.Vc G d W (x i) := by
    intro i σ hσ
    have hV := Vc_nonneg' G d hd hdeg hset.W_nn (x i)
    have hbd : |FA i σ| ≤ CAS * Real.sqrt (SCCutsPre.Vc G d W (x i)) := by
      by_cases h : R0 ≤ R i
      · simp only [hFA, if_pos h]
        exact (HA V G hdeg lam O W (a i) (x i) (hset.row i) h σ hσ).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      · simp only [hFA, if_neg h]
        exact (HS V G hdeg lam hlam W hset.W_nn (a i) (x i) (hset.row i).dart (lt_of_not_ge h)
          σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have h2 : FA i σ ^ 2 ≤ (CAS * Real.sqrt (SCCutsPre.Vc G d W (x i))) ^ 2 := by
      have := abs_le_abs_of_nonneg (abs_nonneg _) hbd
      nlinarith [abs_nonneg (FA i σ), sq_abs (FA i σ), Real.sqrt_nonneg (SCCutsPre.Vc G d W (x i))]
    rw [mul_pow, Real.sq_sqrt hV] at h2
    exact h2
  have hSVb := HSV V G hdeg Pth W hset.W_nn c0 Cj ι x hset.root_A hset.mult_le
  set Z : ℝ := zBat G d Kth c0 Cj Pth + ∑ z, W z with hZ
  have hBnd := HB V G hdeg Pth lam O W ι a x hset hret
  have hCnd := HC V G hdeg Pth lam O W ι a x hset hret Cj
  -- pointwise bound on the support
  have hpt : ∀ σ, 0 < SCProb.hcMu G lam σ →
      c * ∑ i, Lrow G d sl P lam c0 K R0 W O (a i) (x i) σ ^ 2 ≤
        3 * c * CAS ^ 2 * CV * Z + (3 * c * ∑ i, FB i σ ^ 2 + 3 * c * ∑ i, FC i σ ^ 2) := by
    intro σ hσ
    have h1 : ∑ i, Lrow G d sl P lam c0 K R0 W O (a i) (x i) σ ^ 2 ≤
        3 * ∑ i, FA i σ ^ 2 + 3 * ∑ i, FB i σ ^ 2 + 3 * ∑ i, FC i σ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hsplit i σ hσ]; exact sq3_le _ _ _
    have h2 : ∑ i, FA i σ ^ 2 ≤ CAS ^ 2 * CV * Z := by
      calc ∑ i, FA i σ ^ 2 ≤ ∑ i, CAS ^ 2 * SCCutsPre.Vc G d W (x i) :=
            Finset.sum_le_sum fun i _ => hA i σ hσ
        _ = CAS ^ 2 * ∑ i, SCCutsPre.Vc G d W (x i) := by rw [Finset.mul_sum]
        _ ≤ CAS ^ 2 * (CV * Z) := mul_le_mul_of_nonneg_left hSVb (by positivity)
        _ = CAS ^ 2 * CV * Z := by ring
    nlinarith [hc]
  have hFB0 : ∀ σ, 0 ≤ ∑ i, FB i σ ^ 2 := fun σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hFC0 : ∀ σ, 0 ≤ ∑ i, FC i σ ^ 2 := fun σ => Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold SCPositive.logMGF
  calc Real.log (∑ σ, SCProb.hcMu G lam σ *
        Real.exp (c * ∑ i, Lrow G d sl P lam c0 K R0 W O (a i) (x i) σ ^ 2))
      ≤ Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (3 * c * CAS ^ 2 * CV * Z +
          (3 * c * ∑ i, FB i σ ^ 2 + 3 * c * ∑ i, FC i σ ^ 2))) :=
        logMGF_mono_supp hμ0 hμ1 hpt
    _ = 3 * c * CAS ^ 2 * CV * Z + Real.log (∑ σ, SCProb.hcMu G lam σ *
          Real.exp (3 * c * ∑ i, FB i σ ^ 2 + 3 * c * ∑ i, FC i σ ^ 2)) :=
        logMGF_add_const hμ0 hμ1 _ _
    _ ≤ 3 * c * CAS ^ 2 * CV * Z +
          ((1 / 2) * Real.log (∑ σ, SCProb.hcMu G lam σ *
              Real.exp (2 * (3 * c * ∑ i, FB i σ ^ 2))) +
            (1 / 2) * Real.log (∑ σ, SCProb.hcMu G lam σ *
              Real.exp (2 * (3 * c * ∑ i, FC i σ ^ 2)))) := by
        gcongr
        exact logMGF_add_half hμ0 hμ1 _ _
    _ ≤ 3 * c * CAS ^ 2 * CV * Z + ((1 / 2) * (CB * Z) + (1 / 2) * (CC * Z)) := by
        gcongr
        · have e : ∀ σ, 2 * (3 * c * ∑ i, FB i σ ^ 2) = (6 * c) * ∑ i, FB i σ ^ 2 :=
            fun σ => by ring
          simp only [e]
          refine (logMGF_scale hμ0 hμ1 hFB0 (c := 6 * c) (c' := cB) ?_).trans ?_
          · rw [hcdef]; linarith [min_le_left cB cC]
          · exact hBnd
        · have e : ∀ σ, 2 * (3 * c * ∑ i, FC i σ ^ 2) = (6 * c) * ∑ i, FC i σ ^ 2 :=
            fun σ => by ring
          simp only [e]
          refine (logMGF_scale hμ0 hμ1 hFC0 (c := 6 * c) (c' := cC) ?_).trans ?_
          · rw [hcdef]; linarith [min_le_right cB cC]
          · exact hCnd
    _ = (3 * c * CAS ^ 2 * CV + CB / 2 + CC / 2) * Z := by ring

end CritFPTAS.SCBatches
