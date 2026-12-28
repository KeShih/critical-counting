import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportFinal

/-!
# SC-LARGE: proved helpers and the assemblies from the Prop forms (sorry-free)

Design report: `formalization/reports/SCLARGE-design.md` §§4–6. Every theorem here is proved; the
assemblies take the open nodes as hypotheses (their frozen `Prop` forms).

* Log-moment calculus on finite probability spaces: `sum_mu_exp_pos`, `logE_mono`,
  `logE_add_half` (Cauchy–Schwarz: `log E e^{X+Y} ≤ ½ log E e^{2X} + ½ log E e^{2Y}`),
  `logE_le_const`.
* `fwdOcc_mem` (`0 ≤ p^out ≤ 1`), `fwdF_sq_le_one`, `excInd_mem`, `fullBall_mono` (for the frozen
  CUTS-PRE `SCCutsPre.FullBall`, reused since statement review v1).
* `pc_zL`: the fixed (L1) path cost is a path cost (root `pc_theta`, `pc_V0`, `n1a`).
* `l1_of_nodes`: (L1) from [L6], [IPART], [SMALL] (split of the rows by scale and by `I_R`, two
  Cauchy–Schwarz steps).
* `reg_net_of_nodes`: REG-NET from (L2), [L8], [COMB].

Reused (exact names): `SCPositive.hcMu_nonneg`, `hcMu_sum_one`, `spinR_nonneg`, `spinR_le_one`
(`SCPositiveBasic`); `CritFPTAS.lamc_pos`; `Real.sum_mul_le_sqrt_mul_sqrt`, `Real.log_sqrt`,
`Real.log_le_log`, `Finset.sum_filter` (Mathlib); `SCTransport.pc_theta`, `pc_V0`, `isPathCost_add`,
`isPathCost_mono_live`, `SCPathCount.n1a` (root).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

/-! ## Log-moment calculus on a finite probability space -/

section logE

variable {Ω : Type*} [Fintype Ω]

lemma sum_mu_exp_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) :
    0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset Ω), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      have := hz ω hω
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    rw [hμ1] at this; exact one_ne_zero this

lemma logE_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ}
    (h : ∀ ω, F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) :=
  Real.log_le_log (sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω)) (hμ ω))

lemma logE_le_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F : Ω → ℝ} {a : ℝ}
    (h : ∀ ω, F ω ≤ a) : Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ a := by
  refine (logE_mono hμ hμ1 (F' := fun _ => a) h).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hμ1, one_mul, Real.log_exp]

/-- **Cauchy–Schwarz for log-moments**: `log E e^{X+Y} ≤ ½ log E e^{2X} + ½ log E e^{2Y}`. -/
lemma logE_add_half {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F F' : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + F' ω)) ≤
      (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F ω)) +
        (1 / 2) * Real.log (∑ ω, μ ω * Real.exp (2 * F' ω)) := by
  have ha := sum_mu_exp_pos hμ hμ1 (fun ω => 2 * F ω)
  have hb := sum_mu_exp_pos hμ hμ1 (fun ω => 2 * F' ω)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun ω => Real.sqrt (μ ω) * Real.exp (F ω))
    (fun ω => Real.sqrt (μ ω) * Real.exp (F' ω))
  have e1 : ∀ ω, (Real.sqrt (μ ω) * Real.exp (F ω)) * (Real.sqrt (μ ω) * Real.exp (F' ω)) =
      μ ω * Real.exp (F ω + F' ω) := fun ω => by
    rw [Real.exp_add]
    have := Real.mul_self_sqrt (hμ ω)
    calc _ = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (Real.exp (F ω) * Real.exp (F' ω)) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (G : Ω → ℝ) (ω : Ω), (Real.sqrt (μ ω) * Real.exp (G ω)) ^ 2 =
      μ ω * Real.exp (2 * G ω) := fun G ω => by
    rw [mul_pow, Real.sq_sqrt (hμ ω), ← Real.exp_nat_mul]; norm_num
  simp only [e1, e2 F, e2 F'] at hcs
  have hpos := sum_mu_exp_pos hμ hμ1 (fun ω => F ω + F' ω)
  calc Real.log (∑ ω, μ ω * Real.exp (F ω + F' ω))
      ≤ Real.log (Real.sqrt (∑ ω, μ ω * Real.exp (2 * F ω)) *
          Real.sqrt (∑ ω, μ ω * Real.exp (2 * F' ω))) := Real.log_le_log hpos hcs
    _ = _ := by
      rw [Real.log_mul (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt ha.le,
        Real.log_sqrt hb.le]
      ring

end logE

/-! ## Elementary facts on the forward predictions -/

section fwd

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma fwdOcc_mem (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ (n : ℕ) (u v : V), 0 ≤ fwdOcc G d σ n u v ∧ fwdOcc G d σ n u v ≤ 1 := by
  intro n
  induction n with
  | zero => intro u v; exact ⟨spinR_nonneg σ v, spinR_le_one σ v⟩
  | succ n ih =>
    intro u v
    have hl := (lamc_pos hd).le
    set Pr := ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ n v w) with hPr
    have hP0 : 0 ≤ Pr := Finset.prod_nonneg fun w _ => by linarith [(ih v w).2]
    have hx : 0 ≤ lamc d * Pr := mul_nonneg hl hP0
    show 0 ≤ (lamc d * Pr) / (1 + lamc d * Pr) ∧ (lamc d * Pr) / (1 + lamc d * Pr) ≤ 1
    refine ⟨div_nonneg hx (by linarith), ?_⟩
    rw [div_le_one (by linarith)]; linarith

lemma fwdF_sq_le_one (hd : 2 ≤ d) (σ : V → Bool) (s : ℕ) (a z : V) :
    fwdF G d σ s a z ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := fwdOcc_mem G hd σ s a z
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  unfold fwdF
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

lemma excInd_mem {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (R : LgRows ι V) (sD : ℕ → ℕ)
    (σ : V → Bool) (i : ι) : 0 ≤ excInd G d η R sD σ i ∧ excInd G d η R sD σ i ≤ 1 := by
  unfold excInd; split_ifs <;> norm_num

/-- A full tree ball of radius `l` contains the full tree balls of smaller radius. -/
lemma fullBall_mono {x : V} {l l' : ℕ} (h : SCCutsPre.FullBall G d x l) (hl : l' ≤ l) :
    SCCutsPre.FullBall G d x l' :=
  ⟨fun γ hγ hlen => h.1 γ hγ (hlen.trans hl), fun γ hγ γ' hγ' h1 h2 he =>
    h.2 γ hγ γ' hγ' (h1.trans (by omega)) (h2.trans (by omega)) he⟩

end fwd

/-! ## The (L1) path cost is a path cost -/

lemma thetaDy_nonneg' {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) (A : Finset V) : 0 ≤ SCTransport.thetaDy G d K A :=
  tsum_nonneg fun k => by positivity

lemma V0_nonneg' {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) : 0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0 SCTransport.Sop
  refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) ?_))
  have := SCPos0.posE_nonneg G d y
  have : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

/-- **`zL` is a path cost** (transport.md line 3 "A finite sum of such costs has the same property";
`1+Θ` (`pc_theta`), `1+Σ_AV₀` (`pc_V0`), (N1a) (`n1a`)). -/
theorem pc_zL {d : ℕ} (hd : 2 ≤ d) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (Ch : ℝ) (h : SCTransport.ChargeFam),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, 0 ≤ h V G x ∧ h V G x ≤ Ch) →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ y, greenFn G d x y * h V G y ≤ Ch) →
      SCTransport.IsPathCost d (fun V _ _ G _ P => zL G d K (h V G) P) := by
  obtain ⟨K₀, hK₀, Hθ⟩ := SCTransport.pc_theta hd
  refine ⟨K₀, hK₀, fun K hK Ch h hh hGh => ?_⟩
  have hN := SCPathCount.n1a hd
  have h1 := SCTransport.isPathCost_add
    (SCTransport.isPathCost_add (Hθ K hK) (SCTransport.pc_V0 hd Ch h hh hGh)) hN
  obtain ⟨cN, CN, hcN, HN⟩ := hN
  refine SCTransport.isPathCost_mono_live (fun V _ _ G _ hdeg P => ?_)
    (fun V _ _ G _ hdeg P _ => ?_) h1
  · have e1 := (HN V G hdeg).1 P
    have e2 := thetaDy_nonneg' G d K (SCTransport.setA G P)
    have e3 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d (h V G) v :=
      Finset.sum_nonneg fun v _ => V0_nonneg' G d (fun x => (hh V G hdeg x).1) v
    show 1 ≤ 1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
      ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d (h V G) v + SCPathCount.pcN1a d V G P
    linarith
  · show 1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
      ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d (h V G) v + SCPathCount.pcN1a d V G P ≤
      (1 + SCTransport.thetaDy G d K (SCTransport.setA G P)) +
      (1 + ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d (h V G) v) + SCPathCount.pcN1a d V G P
    linarith

lemma one_le_zL {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (K : ℝ) {h : V → ℝ}
    (hh : ∀ x, 0 ≤ h x) (P : List V) : 1 ≤ zL G d K h P := by
  obtain ⟨cN, CN, hcN, HN⟩ := SCPathCount.n1a hd
  have e1 := (HN V G hdeg).1 P
  have e2 := thetaDy_nonneg' G d K (SCTransport.setA G P)
  have e3 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => V0_nonneg' G d hh v
  unfold zL; linarith

/-! ## (L1) from its nodes -/

/-- The three-way split of a row family by scale and by membership in `I_R`. -/
lemma split3 {ι : Type} (p : ι → Prop) [DecidablePred p] (k₀ : ℕ) (sc : ι → ℕ) (X : ι → ℝ)
    (i : ι) :
    (if sc i < k₀ then X i else 0) + (if ¬ p i ∧ k₀ ≤ sc i then X i else 0) +
      (if p i ∧ k₀ ≤ sc i then X i else 0) = X i := by
  by_cases h1 : sc i < k₀
  · have : ¬ k₀ ≤ sc i := by omega
    simp [h1, this]
  · have : k₀ ≤ sc i := by omega
    by_cases h2 : p i <;> simp [h1, h2, this]

/-- **(L1) assembled** from [L6] (rows outside `I_R`), [IPART] (rows in `I_R`, REG-NET) and [SMALL]
(bounded scales), by `log E e^{X+Y+Z'} ≤ ½ log E e^{2X} + ¼ log E e^{4Y} + ¼ log E e^{4Z'}`. -/
theorem l1_of_nodes {d : ℕ} (hd : 2 ≤ d) (h6 : LgL6Stmt d) (hI : LgIPartStmt d)
    (hS : LgSmallStmt d) : LgL1Stmt d := by
  intro lamLo κ Cbias Cs hlo hκ hCb
  obtain ⟨ω₀, hω₀, HI⟩ := hI lamLo κ Cbias Cs hlo hκ hCb
  obtain ⟨ω₁, hω₁, H6⟩ := h6 lamLo κ Cbias Cs hlo hκ hCb
  have hω : 0 < min ω₀ ω₁ := lt_min hω₀ hω₁
  obtain ⟨η₀, hη₀, H6'⟩ := H6 (min ω₀ ω₁) hω (min_le_right _ _)
  refine ⟨η₀, hη₀, fun B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀ => ?_⟩
  obtain ⟨k₁, c₆, C₆, hc₆, hC₆, H6k⟩ :=
    H6' η₀ hη₀ le_rfl B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀
  obtain ⟨k₂, cI, CI, hcI, hCI, HIk⟩ :=
    HI (min ω₀ ω₁) hω (min_le_left _ _) B K C₂ Ch c₀ Cov Nov m hK hC₂ hCh hc₀
  obtain ⟨CS, hCS, HS⟩ := hS B (max k₁ k₂) K C₂ Ch c₀ hK hC₂ hCh hc₀
  set c : ℝ := min c₆ cI / 4 with hc
  have hc0 : 0 < c := by positivity
  have hc6 : 4 * c ≤ c₆ := by rw [hc]; linarith [min_le_left c₆ cI]
  have hcI' : 4 * c ≤ cI := by rw [hc]; linarith [min_le_right c₆ cI]
  refine ⟨c, c * CS + C₆ / 4 + CI / 4, hc0, by positivity,
    fun V _ _ G _ hdeg h W hh hGh hW P lam hlam ι _ _ R sD hH => ?_⟩
  set k₀ := max k₁ k₂
  set I := Iset G d (min ω₀ ω₁) R sD
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => by
    rcases hlam x with h0 | ⟨h1, -⟩
    · rw [h0]
    · linarith
  have hμ := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  have hw : ∀ i, 0 ≤ R.wt i := fun i => (hH.1.1 i).1
  set Z := zL G d K h P + ∑ x, W x with hZ
  have hZ0 : 0 ≤ Z := by
    have := one_le_zL hd G hdeg K (fun x => (hh x).1) P
    have : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
    linarith
  -- the three pieces
  set X : (V → Bool) → ι → ℝ := fun σ i => R.wt i * R.F G d sD σ i ^ 2 * excInd G d η₀ R sD σ i
  set A : (V → Bool) → ℝ := fun σ => ∑ i ∈ univ.filter (fun i => R.sc i < k₀), X σ i
  set Bo : (V → Bool) → ℝ := fun σ => ∑ i ∈ univ.filter (fun i => i ∉ I ∧ k₀ ≤ R.sc i), X σ i
  set Ci : (V → Bool) → ℝ := fun σ => ∑ i ∈ univ.filter (fun i => i ∈ I ∧ k₀ ≤ R.sc i), X σ i
  have hsplit : ∀ σ, lgExc G d η₀ R sD σ = A σ + Bo σ + Ci σ := by
    intro σ
    simp only [A, Bo, Ci, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold lgExc
    exact Finset.sum_congr rfl fun i _ =>
      (split3 (fun i => i ∈ I) k₀ R.sc (X σ) i).symm
  have hX0 : ∀ σ i, 0 ≤ X σ i := fun σ i =>
    mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (excInd_mem (d := d) G η₀ R sD σ i).1
  -- bounds on the pieces
  have hXw : ∀ σ i, X σ i ≤ R.wt i := fun σ i => by
    have h1 := fwdF_sq_le_one G hd σ (sD (R.sc i)) (R.tl i) (R.hd i)
    have h2 := excInd_mem (d := d) G η₀ R sD σ i
    have h3 : R.F G d sD σ i ^ 2 * excInd G d η₀ R sD σ i ≤ 1 := by
      unfold LgRows.F
      nlinarith [sq_nonneg (fwdF G d σ (sD (R.sc i)) (R.tl i) (R.hd i))]
    calc X σ i = R.wt i * (R.F G d sD σ i ^ 2 * excInd G d η₀ R sD σ i) := by
          simp only [X]; ring
      _ ≤ R.wt i * 1 := mul_le_mul_of_nonneg_left h3 (hw i)
      _ = R.wt i := mul_one _
  have hXe : ∀ σ i, X σ i ≤ R.wt i * excInd G d η₀ R sD σ i := fun σ i => by
    have h1 := fwdF_sq_le_one G hd σ (sD (R.sc i)) (R.tl i) (R.hd i)
    have h2 := excInd_mem (d := d) G η₀ R sD σ i
    simp only [X]
    have : R.wt i * R.F G d sD σ i ^ 2 ≤ R.wt i := by
      unfold LgRows.F; nlinarith [hw i]
    nlinarith [h2.1]
  have hXF : ∀ σ i, X σ i ≤ R.wt i * R.F G d sD σ i ^ 2 := fun σ i => by
    have h2 := excInd_mem (d := d) G η₀ R sD σ i
    simp only [X]
    nlinarith [mul_nonneg (hw i) (sq_nonneg (R.F G d sD σ i))]
  have hA : ∀ σ, 2 * c * A σ ≤ 2 * c * (CS * Z) := fun σ => by
    have h1 : A σ ≤ ∑ i ∈ univ.filter (fun i => R.sc i < k₀), R.wt i :=
      Finset.sum_le_sum fun i _ => hXw σ i
    have h2 := HS V G hdeg h W hh hGh hW P ι R hH.1
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hB : ∀ σ, 4 * c * Bo σ ≤ c₆ * ∑ i ∈ univ.filter (fun i => i ∉ I ∧ k₀ ≤ R.sc i),
      R.wt i * excInd G d η₀ R sD σ i := fun σ => by
    have h1 : Bo σ ≤ ∑ i ∈ univ.filter (fun i => i ∉ I ∧ k₀ ≤ R.sc i),
        R.wt i * excInd G d η₀ R sD σ i := Finset.sum_le_sum fun i _ => hXe σ i
    have h0 : 0 ≤ Bo σ := Finset.sum_nonneg fun i _ => hX0 σ i
    nlinarith
  have hC : ∀ σ, 4 * c * Ci σ ≤ cI * ∑ i ∈ univ.filter (fun i => i ∈ I ∧ k₀ ≤ R.sc i),
      R.wt i * R.F G d sD σ i ^ 2 := fun σ => by
    have h1 : Ci σ ≤ ∑ i ∈ univ.filter (fun i => i ∈ I ∧ k₀ ≤ R.sc i),
        R.wt i * R.F G d sD σ i ^ 2 := Finset.sum_le_sum fun i _ => hXF σ i
    have h0 : 0 ≤ Ci σ := Finset.sum_nonneg fun i _ => hX0 σ i
    nlinarith
  have hB' := H6k k₀ (le_max_left _ _) V G hdeg h W hh hGh hW P lam hlam ι R sD hH
  have hC' := HIk k₀ (le_max_right _ _) V G hdeg h W hh hGh hW P lam hlam ι R sD hH
  -- assemble
  have s1 := logE_add_half hμ hμ1 (fun σ => c * A σ) (fun σ => c * (Bo σ + Ci σ))
  have s2 := logE_add_half hμ hμ1 (fun σ => 2 * c * Bo σ) (fun σ => 2 * c * Ci σ)
  have t1 : Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (2 * (c * A σ))) ≤ 2 * c * (CS * Z) :=
    logE_le_const hμ hμ1 fun σ => by have := hA σ; linarith
  have t2 : Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (2 * (2 * c * Bo σ))) ≤ C₆ * Z :=
    (logE_mono hμ hμ1 fun σ => by have := hB σ; linarith).trans hB'
  have t3 : Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (2 * (2 * c * Ci σ))) ≤ CI * Z :=
    (logE_mono hμ hμ1 fun σ => by have := hC σ; linarith).trans hC'
  have e1 : ∀ σ, c * lgExc G d η₀ R sD σ = c * A σ + c * (Bo σ + Ci σ) := fun σ => by
    rw [hsplit]; ring
  have e2 : ∀ σ, 2 * (c * (Bo σ + Ci σ)) = 2 * c * Bo σ + 2 * c * Ci σ := fun σ => by ring
  show Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * lgExc G d η₀ R sD σ)) ≤ _
  simp only [e1]
  simp only [e2] at s1
  nlinarith [s1, s2, t1, t2, t3]

/-! ## REG-NET from its nodes -/

/-- **REG-NET assembled** from (L2) (`M = mF`, `c ≤ m ≤ C`), [L8] (the net) and [COMB]. -/
theorem reg_net_of_nodes {d : ℕ} (hd : 2 ≤ d) (hL2 : LgL2Stmt d) (hL8 : RegL8Stmt d)
    (hC : RegCombStmt) : RegNetStmt d := by
  intro lamLo κ cb hlo hκ hcb hcb4
  obtain ⟨δ, hδ, H8⟩ := hL8 lamLo κ cb hlo hκ hcb hcb4
  refine ⟨δ, hδ, fun Cbias Ccnt Cs m hCb hCc hCs => ?_⟩
  obtain ⟨cN, CN, hcN, hCN, H8'⟩ := H8 Cbias Ccnt m hCb hCc
  obtain ⟨c₁, C₁, hc₁, hC₁, H2⟩ := hL2 lamLo hlo
  obtain ⟨c, C, hc, hC, HC⟩ := hC c₁ (max C₁ c₁) Cs cN CN hc₁ (le_max_of_le_left hC₁) hCs hcN hCN
  refine ⟨c, C, hc, hC, fun V _ _ G _ hdeg lam hlam Z hZ ι _ _ R hw hloc hcnt hmult hsc => ?_⟩
  obtain ⟨N, hN, hNc, hNd⟩ := H8' V G hdeg lam hlam Z hZ ι R hw hloc hcnt hmult
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => by
    rcases hlam x with h0 | ⟨h1, -⟩
    · rw [h0]
    · linarith
  have hμ := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  have hfac : ∀ (σ : V → Bool) (i : ι), ∃ mm : ℝ, 0 < SCProb.hcMu G lam σ →
      c₁ ≤ mm ∧ mm ≤ max C₁ c₁ ∧
        Real.sqrt (R.wt i) * R.M G d lam σ i = mm * R.fvec G d σ i := by
    intro σ i
    by_cases hwi : 0 < R.wt i
    · by_cases hσ : 0 < SCProb.hcMu G lam σ
      · obtain ⟨-, hdep, hadj, hball, hcrit, -⟩ := hloc i hwi
        obtain ⟨-, hM⟩ := H2 V G hdeg lam hlam (R.tl i) (R.hd i) (R.dep i) hadj hdep hcrit.1
        obtain ⟨mm, hm1, hm2, hm3⟩ :=
          hM (fullBall_mono G hball (by omega)) hcrit σ hσ
        refine ⟨mm, fun _ => ⟨hm1, le_max_of_le_left hm2, ?_⟩⟩
        unfold RegRows.M RegRows.fvec RegRows.F
        rw [hm3]; ring
      · exact ⟨c₁, fun h => absurd h hσ⟩
    · have hw0 : R.wt i = 0 := le_antisymm (not_lt.1 hwi) (hw i)
      refine ⟨c₁, fun _ => ⟨le_rfl, le_max_right _ _, ?_⟩⟩
      unfold RegRows.fvec
      rw [hw0, Real.sqrt_zero]; ring
  choose mult hmult using hfac
  have hscal : ∀ v : ι → ℝ, Real.log (∑ σ, SCProb.hcMu G lam σ *
      Real.exp (∑ i, v i * (Real.sqrt (R.wt i) * R.M G d lam σ i))) ≤ Cs * (Z + ∑ i, v i ^ 2) := by
    intro v
    have := hsc v
    unfold logMGF at this
    simp only [mul_assoc] at this
    exact this
  have hres := HC (V → Bool) ι (SCProb.hcMu G lam) hμ hμ1 (fun σ => R.fvec G d σ)
    (fun σ i => Real.sqrt (R.wt i) * R.M G d lam σ i) mult N Z hZ hN
    (fun σ hσ i => hmult σ i hσ) hNc hNd hscal
  have hsq : ∀ σ, ∑ i, R.fvec G d σ i ^ 2 = ∑ i, R.wt i * R.F G d σ i ^ 2 := fun σ =>
    Finset.sum_congr rfl fun i _ => by
      unfold RegRows.fvec; rw [mul_pow, Real.sq_sqrt (hw i)]
  unfold logMGF
  simp only [hsq] at hres
  exact hres

end CritFPTAS.SCLarge
