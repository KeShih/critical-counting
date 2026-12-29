import CritFPTAS.SCLevelsStmts
import CritFPTAS.Probe3LEVELSToy
import CritFPTAS.snprobFinal

/-!
# SC-LEVELS, proved helpers and proved targets (sorry-free)

Obligation `sclevels`; design log `formalization/reports/SCLEVELS-design.md`.

## Contents (all proved, standard axioms)
* `muC_prob`, `fcCut_nonneg`, `fcCut_le_one`, `nestS_abs_le_one`, `rowS_abs_le_one` — forecasts are
  probabilities (the probe's `hS1`, `levels.md:240`).
* `aOf_le_imp` — `a ≤ h` gives a passing radius in `[1, h]` (the first-passage form of (N4)).
* `schur_rect` — the rectangular Schur test in AM–GM form (the (d) clause of LV-N6).
* **`lv_mono : LVMonoStmt d`** — LV-MONO, the (N15) left side is non-increasing in `C₊`
  (LEVELS-VERDICT §1.3; packet C5; U-22).
* **`n18_count_of_record`** — LV-N18's record-to-count step (`levels.md:259–263`).
* **`lv_kappa0_pos`** — `κ₀ > 0` for the LV-N15 rates under an explicit choice following the PARAMS
  order (rows 30, 32, 33, 38a, 44): `C₋ = 48`, `δ = log d/(768(B₂+1))`, `M₀ = ⌈24(B₂+1)⌉₊ + 1`,
  `ε = ε(1/M₀)`, every `C₊ ≥ 2305`, for every record rate `g₁₃ ≤ B₂δ` and `c₁₄ > 0`.
* **`lv_n15_engine_witness_pos`** — non-vacuity of the (N15) engine (`Probe3LEVELS.n15_level`) **at a
  positive rate** `κ₀ = 1/2` (rescaled prefactors at one level), unlike the probe's
  `n15_level_nonvacuous` (κ₀ = 0): every hypothesis discharged by a proof, the E-gate and the A1-gate
  open, left side `3/4`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels

open CritFPTAS.SCCutsPre (Cut)

/-! ## Forecasts are probabilities -/

section Prob

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

theorem muC_nonneg (hd : 2 ≤ d) (σ : V → Bool) : 0 ≤ SCCutsPre.muC G d σ :=
  (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1 σ

theorem condE_mem (μ : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V)
    (f : (V → Bool) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) (hf1 : ∀ σ, f σ ≤ 1) (σ : V → Bool) :
    0 ≤ SCCutsPre.condE μ B f σ ∧ SCCutsPre.condE μ B f σ ≤ 1 := by
  unfold SCCutsPre.condE
  have hnum0 : 0 ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) :=
    sum_nonneg fun τ _ => by split_ifs <;> [exact mul_nonneg (hμ τ) (hf0 τ); exact le_rfl]
  have hden0 : 0 ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) :=
    sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
  have hle : ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) ≤
      ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) :=
    sum_le_sum fun τ _ => by
      split_ifs
      · calc μ τ * f τ ≤ μ τ * 1 := mul_le_mul_of_nonneg_left (hf1 τ) (hμ τ)
          _ = μ τ := mul_one _
      · exact le_rfl
  exact ⟨div_nonneg hnum0 hden0, div_le_one_of_le₀ hle hden0⟩

theorem fcCut_mem (hd : 2 ≤ d) (a : V) (T : Cut V d) (σ : V → Bool) :
    0 ≤ fcCut G d a T σ ∧ fcCut G d a T σ ≤ 1 := by
  unfold fcCut
  exact condE_mem _ (muC_nonneg G hd) _ _
    (fun τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num)
    (fun τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num) _

theorem nestS_abs_le_one (hd : 2 ≤ d) (a : V) (T₁ T₂ : Cut V d) (σ : V → Bool) :
    |nestS G d a T₁ T₂ σ| ≤ 1 := by
  unfold nestS
  obtain ⟨h1, h2⟩ := fcCut_mem G hd a T₁ σ
  obtain ⟨h3, h4⟩ := fcCut_mem G hd a T₂ σ
  rw [abs_le]; constructor <;> linarith

theorem rowS_abs_le_one (hd : 2 ≤ d) {ι : Type} (v : ℕ → V) (F : LvRows V d ι) (r : ℕ)
    (x : ι × Fin 3) (σ : V → Bool) : |rowS G v F r x σ| ≤ 1 := by
  rw [rowS_eq, abs_mul]
  have hs : |rowSign x.2| = 1 := by unfold rowSign; split_ifs <;> simp
  rw [hs, one_mul]
  exact nestS_abs_le_one G hd _ _ _ σ

end Prob

/-! ## `V₀ ≥ 0` and `zN5 ≥ 1` -/

section Costs

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

theorem cutCharge_nonneg (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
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

theorem V0c_nonneg (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.V0c G d x := by
  unfold SCCutsPre.V0c SCTransport.V0
  refine le_min zero_le_one ?_
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y)
      (add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
        (cutCharge_nonneg G hd hdeg y)))

theorem pcN1a_ge_one (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    1 ≤ SCPathCount.pcN1a d V G P := by
  obtain ⟨c, C, hc, h⟩ := (SCPathCount.n1a_path hd).1
  exact (h V G hdeg).1 P

theorem zN5_ge_one (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    1 ≤ zN5 G d P := by
  unfold zN5
  have := pcN1a_ge_one G hd hdeg P
  have : 0 ≤ ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x :=
    Finset.sum_nonneg fun x _ => V0c_nonneg G hd hdeg x
  linarith

end Costs

/-! ## The first-passage form of `aOf` -/

theorem aOf_le_imp {p : ℕ → Prop} {h : ℕ} (hle : SC.Phi.Geo3.aOf p ≤ (h : ℕ∞)) :
    ∃ r, 1 ≤ r ∧ r ≤ h ∧ p r := by
  classical
  unfold SC.Phi.Geo3.aOf at hle
  split_ifs at hle with hex
  · have hs := Nat.find_spec hex
    exact ⟨Nat.find hex, hs.1, by exact_mod_cast hle, hs.2⟩
  · exact absurd (top_le_iff.1 hle) (ENat.natCast_ne_top h)

/-! ## The rectangular Schur test (AM–GM form) -/

theorem schur_rect {V : Type} [Fintype V] (J : Finset ℕ) (M : ℕ → V → ℝ)
    (hM : ∀ i z, 0 ≤ M i z) {R Cc s : ℝ} (hs : 0 < s)
    (hrow : ∀ i ∈ J, ∑ z, M i z ≤ R) (hcol : ∀ z, ∑ i ∈ J, M i z ≤ Cc)
    (x : ℕ → ℝ) (y : V → ℝ) :
    ∑ i ∈ J, ∑ z, |x i| * M i z * |y z| ≤
      (s * R * ∑ i ∈ J, x i ^ 2 + Cc / s * ∑ z, y z ^ 2) / 2 := by
  have hpt : ∀ i z, |x i| * M i z * |y z| ≤
      (s / 2) * (x i ^ 2 * M i z) + (1 / (2 * s)) * (y z ^ 2 * M i z) := by
    intro i z
    have h1 : 2 * (|x i| * |y z|) ≤ s * x i ^ 2 + y z ^ 2 / s := by
      have hsq : 0 ≤ (s * |x i| - |y z|) ^ 2 := sq_nonneg _
      have e2 : |x i| ^ 2 = x i ^ 2 := sq_abs _
      have e3 : |y z| ^ 2 = y z ^ 2 := sq_abs _
      have key : 2 * s * (|x i| * |y z|) ≤ s ^ 2 * x i ^ 2 + y z ^ 2 := by nlinarith
      have : s * (2 * (|x i| * |y z|)) ≤ s * (s * x i ^ 2 + y z ^ 2 / s) := by
        rw [mul_add, show s * (y z ^ 2 / s) = y z ^ 2 by field_simp]; nlinarith
      exact le_of_mul_le_mul_left this hs
    have h2 := mul_le_mul_of_nonneg_left h1 (hM i z)
    have e : (s / 2) * (x i ^ 2 * M i z) + (1 / (2 * s)) * (y z ^ 2 * M i z) =
        M i z * (s * x i ^ 2 + y z ^ 2 / s) / 2 := by field_simp
    rw [e]
    nlinarith [abs_nonneg (x i), abs_nonneg (y z)]
  have hA : ∑ i ∈ J, ∑ z, x i ^ 2 * M i z ≤ R * ∑ i ∈ J, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    nlinarith [hrow i hi, sq_nonneg (x i)]
  have hB : ∑ i ∈ J, ∑ z, y z ^ 2 * M i z ≤ Cc * ∑ z, y z ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_sum]
    nlinarith [hcol z, sq_nonneg (y z)]
  calc ∑ i ∈ J, ∑ z, |x i| * M i z * |y z|
      ≤ ∑ i ∈ J, ∑ z, ((s / 2) * (x i ^ 2 * M i z) + (1 / (2 * s)) * (y z ^ 2 * M i z)) :=
        sum_le_sum fun i _ => sum_le_sum fun z _ => hpt i z
    _ = (s / 2) * ∑ i ∈ J, ∑ z, x i ^ 2 * M i z +
          (1 / (2 * s)) * ∑ i ∈ J, ∑ z, y z ^ 2 * M i z := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ (s / 2) * (R * ∑ i ∈ J, x i ^ 2) + (1 / (2 * s)) * (Cc * ∑ z, y z ^ 2) := by
        gcongr
    _ = (s * R * ∑ i ∈ J, x i ^ 2 + Cc / s * ∑ z, y z ^ 2) / 2 := by field_simp

/-! ## LV-MONO -/

theorem capH_mono_C {C C' : ℕ} (h : C ≤ C') (a : ℕ∞) :
    Probe3LEVELS.capH C a ≤ Probe3LEVELS.capH C' a := by
  unfold Probe3LEVELS.capH
  exact mul_le_mul' (by exact_mod_cast h) le_rfl

/-- **LV-MONO** (proved). -/
theorem lv_mono (d : ℕ) : LVMonoStmt d := by
  intro V _ _ G _ v N Cm Cp Cp' hCp ι _ F r ell i σ
  have hF : SC.Phi.Geo3.capFi G v Cp N (F.pos i) ≤ SC.Phi.Geo3.capFi G v Cp' N (F.pos i) :=
    capH_mono_C hCp _
  have key : |rowE G v N Cm Cp' F r i σ| ≤ |rowE G v N Cm Cp F r i σ| := by
    unfold rowE Probe3LEVELS.Eval
    rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (Probe3LEVELS.ind_nonneg _), abs_of_nonneg (Probe3LEVELS.ind_nonneg _),
      abs_of_nonneg (Probe3LEVELS.ind_nonneg _)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Probe3LEVELS.ind_mono fun h => ⟨le_trans hF h.1, h.2⟩) (Probe3LEVELS.ind_nonneg _))
      (abs_nonneg _)
  linarith

/-! ## LV-N18: a record bound gives the static-gate count -/

/-- **LV-N18** (`levels.md:259–263`): selected gates inherit the record size bound. -/
theorem n18_count_of_record {Ω ι ρ : Type*} [Fintype Ω] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (ν : Ω → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1) (gate : ι → Ω → Prop)
    (Rec : Ω → ρ) (sel : ρ → ι → Prop) (sz : ρ → ℝ) {Csel B : ℝ} (hCsel : 0 ≤ Csel)
    (hsel : ∀ σ i, gate i σ → sel (Rec σ) i)
    (hsz : ∀ q, ∑ i, Probe3LEVELS.ind (sel q i) ≤ Csel * sz q)
    (hrec : ∑ σ, ν σ * sz (Rec σ) + SCProb.entR ν Rec ≤ B) :
    ∑ σ, ν σ * ∑ i, Probe3LEVELS.ind (gate i σ) ≤ Csel * B := by
  classical
  have hpt : ∀ σ, ∑ i, Probe3LEVELS.ind (gate i σ) ≤ Csel * sz (Rec σ) := by
    intro σ
    calc ∑ i, Probe3LEVELS.ind (gate i σ)
        ≤ ∑ i, Probe3LEVELS.ind (sel (Rec σ) i) := by
          refine sum_le_sum fun i _ => Probe3LEVELS.ind_mono (hsel σ i)
      _ ≤ Csel * sz (Rec σ) := hsz (Rec σ)
  have h1 : ∑ σ, ν σ * ∑ i, Probe3LEVELS.ind (gate i σ) ≤
      Csel * ∑ σ, ν σ * sz (Rec σ) := by
    calc ∑ σ, ν σ * ∑ i, Probe3LEVELS.ind (gate i σ)
        ≤ ∑ σ, ν σ * (Csel * sz (Rec σ)) := by
          exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν σ)
      _ = Csel * ∑ σ, ν σ * sz (Rec σ) := by rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
  have hent : 0 ≤ SCProb.entR ν Rec := Probe3LEVELS.entR_nonneg ν hν hν1 Rec
  have h2 : ∑ σ, ν σ * sz (Rec σ) ≤ B := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hCsel)

/-! ## κ₀ > 0 for the LV-N15 rates (the PARAMS order, explicit) -/

/-- The explicit `M₀` of `lv_kappa0_pos`. -/
def M0pick (B2 : ℝ) : ℕ := ⌈24 * (B2 + 1)⌉₊ + 1

/-- **κ₀ > 0** for the LV-N15 rates (`levels.md:235–240`; PARAMS rows 30, 32, 33, 33b, 38a, 44):
with `c_t = ½ − 1/A₀` (`A₀ ≥ 4`), `C₋ = 48`, `δ = log d/(768(B₂+1))`, `M₀ = M0pick B₂`,
`ε = ε(1/M₀)`, any record rate `0 ≤ g₁₃ ≤ B₂δ`, any `c₁₄ > 0` and every `C₊ ≥ 2305`:
`kappa0 c₁ c₂(1) c₂(1/M₀) g₁₃ b₅ δ c₁₄ C₋ C₊ M₀ > 0`. -/
theorem lv_kappa0_pos {d : ℕ} (hd : 2 ≤ d) {A0 : ℕ} (hA0 : 4 ≤ A0) {B2 g13 c14 : ℝ}
    (hB2 : 0 ≤ B2) (hg13 : g13 ≤ B2 * (Real.log d / (768 * (B2 + 1)))) (hc14 : 0 < c14)
    {Cp : ℕ} (hCp : 2305 ≤ Cp) :
    0 < Probe3LEVELS.kappa0
      (c1N9 d (1 / 2 - 1 / (A0 : ℝ)) (epsN9 d (1 / 2 - 1 / (A0 : ℝ)) 48 (1 / (M0pick B2 : ℝ))))
      (c2N9 d (1 / 2 - 1 / (A0 : ℝ)) 48 1
        (epsN9 d (1 / 2 - 1 / (A0 : ℝ)) 48 (1 / (M0pick B2 : ℝ))))
      (c2N9 d (1 / 2 - 1 / (A0 : ℝ)) 48 (1 / (M0pick B2 : ℝ))
        (epsN9 d (1 / 2 - 1 / (A0 : ℝ)) 48 (1 / (M0pick B2 : ℝ))))
      g13 (b5N5 d) (Real.log d / (768 * (B2 + 1))) c14 48 Cp (M0pick B2) := by
  set L := Real.log d with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  set ct : ℝ := 1 / 2 - 1 / (A0 : ℝ) with hct
  have hA0r : (4 : ℝ) ≤ A0 := by exact_mod_cast hA0
  have hct1 : 1 / 4 ≤ ct := by
    rw [hct]; have : 1 / (A0 : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hct2 : ct ≤ 1 / 2 := by
    rw [hct]
    have : 0 ≤ 1 / (A0 : ℝ) := by positivity
    linarith
  set M0 : ℕ := M0pick B2 with hM0
  have hM0r : (24 * (B2 + 1) + 1 : ℝ) ≤ M0 := by
    rw [hM0, M0pick]; push_cast; linarith [Nat.le_ceil (24 * (B2 + 1))]
  have hM0pos : (0 : ℝ) < M0 := by linarith
  have hM01 : (1 : ℝ) ≤ M0 := by linarith
  set ε := epsN9 d ct 48 (1 / (M0 : ℝ)) with hε
  have hεpos : 0 < ε := by
    rw [hε, epsN9]; refine lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ ct * L / 6 := min_le_left _ _
  have hε2 : ε ≤ (1 / (M0 : ℝ)) * L / (24 * 48) := by
    rw [hε, epsN9]
    refine le_trans (min_le_right _ _) (le_of_eq ?_)
    push_cast; ring
  have hε3 : ε ≤ 1 * L / (24 * 48) := by
    refine le_trans hε2 ?_
    have : (1 / (M0 : ℝ)) ≤ 1 := by rw [div_le_one hM0pos]; exact hM01
    have h48 : (0 : ℝ) < 24 * 48 := by norm_num
    rw [div_le_div_iff_of_pos_right h48]; nlinarith
  -- the a-priori bounds
  have hc1 : ct * L / 2 ≤ c1N9 d ct ε := c1N9_apriori hd hε1
  have hc2 : 1 * L / (8 * ((48 : ℕ) : ℝ)) ≤ c2N9 d ct 48 1 ε :=
    c2N9_apriori hd (by norm_num) le_rfl hct1 (by simpa using hε3)
  have hc3 : (1 / (M0 : ℝ)) * L / (8 * ((48 : ℕ) : ℝ)) ≤ c2N9 d ct 48 (1 / (M0 : ℝ)) ε :=
    c2N9_apriori hd (by norm_num) (by rw [div_le_one hM0pos]; exact hM01) hct1
      (by simpa using hε2)
  have hc3pos : 0 < c2N9 d ct 48 (1 / (M0 : ℝ)) ε := lt_of_lt_of_le (by positivity) hc3
  have hmin : L / 384 ≤ min (c1N9 d ct ε) (c2N9 d ct 48 1 ε) := by
    refine le_min ?_ ?_
    · have : L / 384 ≤ ct * L / 2 := by nlinarith
      linarith
    · have : (1 : ℝ) * L / (8 * ((48 : ℕ) : ℝ)) = L / 384 := by push_cast; ring
      linarith
  set δ := L / (768 * (B2 + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hB2δ : B2 * δ ≤ L / 768 := by
    rw [hδ]
    have h1 : B2 / (B2 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc B2 * (L / (768 * (B2 + 1))) = (B2 / (B2 + 1)) * (L / 768) := by field_simp
      _ ≤ 1 * (L / 768) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L / 768 := one_mul _
  have hb5 : b5N5 d = 3 * L := rfl
  have hCpr : (2305 : ℝ) ≤ Cp := by exact_mod_cast hCp
  apply Probe3LEVELS.kappa0_pos
  · -- b₅/C₊ < min(c₁,c₂)/2
    rw [hb5]
    have : 3 * L / (Cp : ℝ) ≤ 3 * L / 2305 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have : 3 * L / 2305 < L / 768 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  · -- g₁₃ < min(c₁,c₂)
    have : L / 768 < L / 384 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  · -- b₅/C₋ < c₁
    rw [hb5]
    have : 3 * L / ((48 : ℕ) : ℝ) < ct * L / 2 := by
      push_cast
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  · exact hc3pos
  · -- b₅/(M₀C₋) < 2δ
    rw [hb5, hδ]
    have hden : (0 : ℝ) < (M0 : ℝ) * ((48 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hden]
    push_cast
    have hB1 : (0 : ℝ) < B2 + 1 := by linarith
    have : 2 * (L / (768 * (B2 + 1))) * (M0 * 48) = L * M0 / (8 * (B2 + 1)) := by
      field_simp; ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  · exact hc14

/-! ## The (N15) engine at a positive rate (non-vacuity witness) -/

open CritFPTAS.Probe3LEVELS in
/-- **Non-vacuity of the (N15) engine at a positive rate.** In the one-site instance of the probe
(`Z = ι = P = ρ = Unit`, uniform `μ = ν`, `a⁻ = a⁺ = 0`, `C₋ = 2`, `C₊ = 1`, `M₀ = 1`, `r = 1`,
`R = 2`, `ℓ = 0`, one nested change equal to the heat-bath residual), now with **positive rates**
`c₁ = c₂ = c₃ = c₁₄ = δ = 1`, `g₁₃ = b₅ = 0`, so `κ₀ = 1/2`, and the prefactors rescaled at the
level `r = 1` (`C₁ = C₂ = C₃ = e`): every hypothesis of `n15_level` is discharged by a proof, the
E-gate and the A1-gate are open, and the left side equals `3/4 > 0`. -/
theorem lv_n15_engine_witness_pos :
    let lhs := ∑ σ, wMu σ * ∑ i : Unit,
      (Aval 1 (fun _ => 2) (fun i => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i)))
          (fun _ _ => 0) wS i σ ^ 2 +
        |Eval 1 (fun _ => 2) (fun i => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i)))
          (fun i => capH 1 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i))) wS i σ|)
    0 < kappa0 1 1 1 0 0 1 1 2 1 1 ∧ lhs = 3 / 4 ∧
    lhs ≤ Cn15 1 1 (Real.exp 1) (Real.exp 1) (Real.exp 1) 1 1 0 *
      Real.exp (-(kappa0 1 1 1 0 0 1 1 2 1 1) * (1 : ℕ)) * (1 + SCProb.kl wMu wMu) := by
  intro lhs
  have hval : lhs = 3 / 4 := by
    show ∑ σ, wMu σ * ∑ _i : Unit, _ = 3 / 4
    simp only [Fintype.univ_unit, sum_singleton]
    rw [sum_congr rfl fun σ _ => by rw [w_value σ]]
    rw [← sum_mul, wMu_sum, one_mul]
  have hk : 0 < kappa0 1 1 1 0 0 1 1 2 1 1 := by
    unfold kappa0; norm_num
  refine ⟨hk, hval, ?_⟩
  have he : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-1 * ((1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; norm_num
  exact n15_level (ι := Unit) (P := Unit) (ρ := Unit)
    (Cm := 2) (Cp := 1) (M0 := 1) (by norm_num) (by norm_num) le_rfl
    (C5 := 1) (b5 := 0) (mult := 1) (C1 := Real.exp 1) (c1 := 1) (C2 := Real.exp 1) (c2 := 1)
    (C3 := Real.exp 1) (c3 := 1)
    (Csel := 1) (C13 := 1) (g13 := 0) (C14 := 0) (c14 := 1) (Ccand := 3) (bcand := 0) (δ := 1)
    zero_le_one le_rfl zero_le_one (Real.exp_pos 1).le (Real.exp_pos 1).le (Real.exp_pos 1).le
    zero_le_one zero_le_one le_rfl le_rfl (by norm_num) (by norm_num)
    (g := 0) (A0 := 0) (M := 0) (Nstar := 0) le_rfl
    wMu (fun _ => by norm_num [wMu]) wMu_sum wMu (fun _ => by norm_num [wMu]) wMu_sum
    (fun _ h => h) 1 (by norm_num) (Zc := 1) zero_le_one
    (fun _ => ()) (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ _ => 0)
    wS (fun _ _ => 0) wc wL wL
    (fun x z => by unfold wL; split_ifs <;> norm_num) (fun x z => by unfold wL; split_ifs <;> norm_num)
    (fun _ => 0) (fun _ => ()) (fun _ _ => True) (fun _ => 1) (fun _ _ => False)
    (κ1 := 1) (κ2 := 1) (a := 0)
    (fun h => by simp [ind])
    (fun h => by simp [ind])
    (fun p => by simp [ind])
    (fun x _ σ _ => by
      simp only [wS, wc, Fintype.univ_unit, sum_singleton, add_zero]
      split_ifs <;> simp)
    (fun x _ z σ => rfl)
    (fun x _ z σ _ => by unfold wc wL; split_ifs <;> norm_num)
    (fun x _ σ _ => by simp)
    (fun x _ z σ _ _ => w_flip x z σ)
    (fun x _ _ => by
      have h1 : Real.exp 1 * Real.exp (-1 * ((1 : ℕ) : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      simp only [wL, Fintype.univ_unit, sum_singleton]
      rw [h1]
      split_ifs <;> norm_num)
    zero_le_one (by linarith [he]) (w_norm _)
    zero_le_one (by linarith [he]) (w_norm _)
    (fun _ _ _ _ _ => trivial)
    (fun q => by simp only [Fintype.univ_unit, sum_singleton, mul_one]; exact ind_le_one _)
    (fun _ => zero_le_one)
    (by rw [w_entR, w_klself]; simp [wMu_sum])
    w_abs le_rfl (by positivity) (fun x σ _ _ h => absurd h (by simp))
    (fun I _ => by simp [ind])

end CritFPTAS.SCLevels
