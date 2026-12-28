import CritFPTAS.SCStopsN_u7_dom

/-!
# scstops node `u7_moment` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u7_moment`; proved here as
`CritFPTAS.SCStops.N.u7_moment` with the verbatim type. Source `stops.md:93` (second inequality),
`:96` ("Hölder across fixed multiplicities or with weights proportional to the span discounts").
Proof: split `ℰ_U = Z + 𝒴 + X₁ + X₂ + Det + n17(κ″)` with `X₁ = Σ_k e^{-δ′h_k} D3_k`,
`X₂ = Σ_k e^{-δ′h_k} D5_k`; `Det ≤ (C_{Z2} WtB(δ′) + C_x WtB(δ′−η_x)) Z` (`fam_weight_le`);
`n17(κ″) ≤ n17(κ′)`; Jensen in thirds (`exp_wsum_le`); each `X_j` by `fam_moment` (Jensen with
weights `e^{-δ′h_k}/Wt`, slack at `0`, then rate lowering `Probe2A5.sum_exp_rate_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCStops.N

open Finset Real

/-- Span-discounted family moment: `E_μ exp(a Σ_k w_k D_k) ≤ e^L` when each `E_μ e^{cD_k} ≤ e^L`,
`Σ_k w_k ≤ Wt` and `a Wt ≤ c`. -/
theorem fam_moment {Ω K : Type} [Fintype Ω] [Fintype K] (μ : Ω → ℝ) (hμ : IsProb μ)
    (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k) {Wt : ℝ} (hWt : 0 < Wt) (hsum : ∑ k, w k ≤ Wt)
    (D : K → Ω → ℝ) {c a L : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (haW : a * Wt ≤ c) (hL : 0 ≤ L)
    (hD : ∀ k, ∑ σ, μ σ * Real.exp (c * D k σ) ≤ Real.exp L) :
    ∑ σ, μ σ * Real.exp (a * ∑ k, w k * D k σ) ≤ Real.exp L := by
  set θ : K → ℝ := fun k => w k / Wt with hθ
  have hθ0 : ∀ k ∈ (univ : Finset K), 0 ≤ θ k := fun k _ => div_nonneg (hw0 k) hWt.le
  have hθ1 : ∑ k, θ k ≤ 1 := by
    rw [hθ]; simp only; rw [← sum_div, div_le_one hWt]; exact hsum
  have hpt : ∀ σ, Real.exp (a * ∑ k, w k * D k σ) ≤
      ∑ k, θ k * Real.exp (a * Wt * D k σ) + (1 - ∑ k, θ k) := by
    intro σ
    have e : a * ∑ k, w k * D k σ = ∑ k, θ k * (a * Wt * D k σ) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [hθ]; field_simp
    rw [e]; exact exp_wsum_le univ θ (fun k => a * Wt * D k σ) hθ0 hθ1
  have hrate : ∀ k, ∑ σ, μ σ * Real.exp (a * Wt * D k σ) ≤ Real.exp L := by
    intro k
    have h0 : 0 ≤ a * Wt / c := div_nonneg (mul_nonneg ha hWt.le) hc.le
    have h1 : a * Wt / c ≤ 1 := by rw [div_le_one hc]; exact haW
    have h := Probe2A5.sum_exp_rate_le μ hμ.1 hμ.2.le (fun σ => c * D k σ) h0 h1 (hD k)
    have e : ∀ σ, a * Wt / c * (c * D k σ) = a * Wt * D k σ := fun σ => by field_simp
    simp only [e] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have hL1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  calc ∑ σ, μ σ * Real.exp (a * ∑ k, w k * D k σ)
      ≤ ∑ σ, μ σ * (∑ k, θ k * Real.exp (a * Wt * D k σ) + (1 - ∑ k, θ k)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ.1 σ)
    _ = ∑ k, θ k * ∑ σ, μ σ * Real.exp (a * Wt * D k σ) + (1 - ∑ k, θ k) * ∑ σ, μ σ := by
        have e1 : ∑ σ, μ σ * (∑ k, θ k * Real.exp (a * Wt * D k σ) + (1 - ∑ k, θ k)) =
            ∑ σ, μ σ * ∑ k, θ k * Real.exp (a * Wt * D k σ) + ∑ σ, μ σ * (1 - ∑ k, θ k) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun σ _ => by ring
        have e2 : ∑ σ, μ σ * ∑ k, θ k * Real.exp (a * Wt * D k σ) =
            ∑ k, θ k * ∑ σ, μ σ * Real.exp (a * Wt * D k σ) := by
          simp only [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun σ _ => by ring
        have e3 : ∑ σ, μ σ * (1 - ∑ k, θ k) = (1 - ∑ k, θ k) * ∑ σ, μ σ := by
          rw [← sum_mul, mul_comm]
        rw [e1, e2, e3]
    _ ≤ ∑ k, θ k * Real.exp L + (1 - ∑ k, θ k) * 1 := by
        rw [hμ.2]
        exact add_le_add (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrate k) (hθ0 k hk))
          le_rfl
    _ ≤ Real.exp L := by
        rw [← sum_mul]
        have : 0 ≤ ∑ k, θ k := sum_nonneg hθ0
        nlinarith

/-- Jensen in thirds. -/
theorem exp_third (a b c : ℝ) :
    Real.exp ((a + b + c) / 3) ≤ (Real.exp a + Real.exp b + Real.exp c) / 3 := by
  have h := exp_wsum_le (univ : Finset (Fin 3)) (fun _ => (1 : ℝ) / 3) ![a, b, c]
    (fun _ _ => by norm_num) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  have e1 : 1 / 3 * a + 1 / 3 * b + 1 / 3 * c = (a + b + c) / 3 := by ring
  have e2 : 1 / 3 * Real.exp a + 1 / 3 * Real.exp b + 1 / 3 * Real.exp c +
      (1 - (1 / 3 + 1 / 3 + 1 / 3)) = (Real.exp a + Real.exp b + Real.exp c) / 3 := by ring
  rw [e1, e2] at h; exact h

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem sum_win [Fintype ι] [Fintype K] [DecidableEq K] (X : Sys Ω ι Λ Y Ex P K) (δ' : ℝ)
    (f : ι → ℝ) :
    ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * f i =
      ∑ k, Real.exp (-(δ' * X.spanK k)) * ∑ i ∈ univ.filter (fun i => X.win i = k), f i := by
  rw [← Finset.sum_fiberwise univ X.win]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

theorem n17_mono [Fintype ι] (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (b₀ : ℝ) {κ'' κ' : ℝ}
    (h : κ'' ≤ κ') (σ : Ω) : X.n17score d b₀ κ'' σ ≤ X.n17score d b₀ κ' σ := by
  unfold Sys.n17score
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine add_le_add le_rfl (sum_le_sum fun r _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) (abs_nonneg _))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))

theorem u7_moment (c3 C3 c5 C5 c17 C17 CZ2 Cx ηx δ' : ℝ) (c0 : ℕ) (hc3 : 0 < c3)
    (hC3 : 0 ≤ C3) (hc5 : 0 < c5) (hC5 : 0 ≤ C5) (hc17 : 0 < c17) (hC17 : 0 ≤ C17)
    (hCZ2 : 0 ≤ CZ2) (hCx : 0 ≤ Cx) (hηx : 0 ≤ ηx) (hηδ : ηx < δ') :
    ∃ cU CU : ℝ, 0 < cU ∧ 0 ≤ CU ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Fintype K]
        [DecidableEq K] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
        (β κ κ₁ κU ε' κ'' κ' Z Yb : ℝ),
        IsProb μ → 0 ≤ Z → 0 ≤ Yb → κ'' ≤ κ' → X.OffCount c0 →
        (∀ k, ∑ σ, μ σ * Real.exp (c3 * ∑ i ∈ univ.filter (fun i => X.win i = k),
          X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤ Real.exp (C3 * Z)) →
        (∀ k, ∑ σ, μ σ * Real.exp (c5 * ∑ i ∈ univ.filter (fun i => X.win i = k),
          ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤ Real.exp (C5 * Z)) →
        X.U7In d μ ε' κ' c17 C17 CZ2 Cx ηx Z Yb →
        ∑ σ, μ σ * Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ) ≤
          Real.exp (CU * (Z + Yb)) := by
  have hδ0 : 0 < δ' := lt_of_le_of_lt hηx hηδ
  have hδx : 0 < δ' - ηx := by linarith
  set W1 := WtB δ' c0 with hW1
  set W2 := WtB (δ' - ηx) c0 with hW2
  have hW10 : 0 ≤ W1 := WtB_nonneg hδ0 c0
  have hW20 : 0 ≤ W2 := WtB_nonneg hδx c0
  set Wt := W1 + 1 with hWt
  have hWt0 : 0 < Wt := by linarith
  set cU := min (min (c3 / (3 * Wt)) (c5 / (3 * Wt))) (c17 / 3) with hcU
  have hcU0 : 0 < cU := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hcU3 : 3 * cU * Wt ≤ c3 := by
    have : cU ≤ c3 / (3 * Wt) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hcU5 : 3 * cU * Wt ≤ c5 := by
    have : cU ≤ c5 / (3 * Wt) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hcU17 : 3 * cU ≤ c17 := by
    have : cU ≤ c17 / 3 := min_le_right _ _
    linarith
  set Cdet := CZ2 * W1 + Cx * W2 with hCdet
  have hCdet0 : 0 ≤ Cdet := by positivity
  refine ⟨cU, cU * (1 + Cdet) + (C3 + C5 + C17), hcU0, by positivity, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ μ X d CB M Nst β κ κ₁ κU ε' κ'' κ' Z Yb hμ hZ hY hκ hoff h3 h5 hU7
  obtain ⟨hN17, hZ2, hX⟩ := hU7
  set w : K → ℝ := fun k => Real.exp (-(δ' * X.spanK k)) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => (Real.exp_pos _).le
  have hwsum : ∑ k, w k ≤ Wt := by
    have := fam_weight_le X.spanK c0 hoff hδ0
    rw [hWt]; linarith
  set D3 : K → Ω → ℝ := fun k σ => ∑ i ∈ univ.filter (fun i => X.win i = k),
    X.dsc CB M Nst β κ κ₁ i σ ^ 2 with hD3
  set D5 : K → Ω → ℝ := fun k σ => ∑ i ∈ univ.filter (fun i => X.win i = k),
    ∑ g ∈ X.gaps i, X.Tsq κU i g σ with hD5
  set X1 : Ω → ℝ := fun σ => ∑ k, w k * D3 k σ with hX1
  set X2 : Ω → ℝ := fun σ => ∑ k, w k * D5 k σ with hX2
  set N' : Ω → ℝ := fun σ => X.n17score d ε' κ' σ with hN'
  -- the deterministic part
  have hdet : ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * (X.bstar i ^ 2 + X.extra i ^ 2) ≤
      Cdet * Z := by
    rw [sum_win X δ']
    have hk : ∀ k, Real.exp (-(δ' * X.spanK k)) *
        ∑ i ∈ univ.filter (fun i => X.win i = k), (X.bstar i ^ 2 + X.extra i ^ 2) ≤
        CZ2 * Z * w k + Cx * Z * Real.exp (-((δ' - ηx) * X.spanK k)) := by
      intro k
      rw [sum_add_distrib, mul_add]
      have hb := hZ2 k
      have hx := hX k
      have e1 : Real.exp (-(δ' * X.spanK k)) * (Cx * Real.exp (ηx * X.spanK k) * Z) =
          Cx * Z * Real.exp (-((δ' - ηx) * X.spanK k)) := by
        rw [show -((δ' - ηx) * (X.spanK k : ℝ)) = -(δ' * X.spanK k) + ηx * X.spanK k by ring,
          Real.exp_add]; ring
      have hE := (Real.exp_pos (-(δ' * X.spanK k))).le
      have h1 := mul_le_mul_of_nonneg_left hb hE
      have h2 := mul_le_mul_of_nonneg_left hx hE
      rw [e1] at h2
      have e2 : Real.exp (-(δ' * X.spanK k)) * (CZ2 * Z) = CZ2 * Z * w k := by rw [hw]; ring
      rw [e2] at h1
      linarith
    calc ∑ k, Real.exp (-(δ' * X.spanK k)) *
          ∑ i ∈ univ.filter (fun i => X.win i = k), (X.bstar i ^ 2 + X.extra i ^ 2)
        ≤ ∑ k, (CZ2 * Z * w k + Cx * Z * Real.exp (-((δ' - ηx) * X.spanK k))) := sum_le_sum fun k _ => hk k
      _ = CZ2 * Z * ∑ k, w k + Cx * Z * ∑ k, Real.exp (-((δ' - ηx) * X.spanK k)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ CZ2 * Z * W1 + Cx * Z * W2 := by
          have h1 : ∑ k, w k ≤ W1 := fam_weight_le X.spanK c0 hoff hδ0
          have h2 : ∑ k, Real.exp (-((δ' - ηx) * X.spanK k)) ≤ W2 := fam_weight_le X.spanK c0 hoff hδx
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCZ2 hZ)
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCx hZ)
          linarith
      _ = Cdet * Z := by rw [hCdet]; ring
  -- pointwise decomposition of ℰ_U
  have hEU : ∀ σ, X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ ≤
      (Z + Yb + Cdet * Z) + (X1 σ + X2 σ + N' σ) := by
    intro σ
    have e : X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ = Z + Yb +
        (∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * X.dsc CB M Nst β κ κ₁ i σ ^ 2 +
          ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * ∑ g ∈ X.gaps i, X.Tsq κU i g σ +
          ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * (X.bstar i ^ 2 + X.extra i ^ 2)) +
        X.n17score d ε' κ'' σ := by
      unfold Sys.EU; congr 2
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    have e1 : ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * X.dsc CB M Nst β κ κ₁ i σ ^ 2 = X1 σ := by
      rw [sum_win X δ']
    have e2 : ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * ∑ g ∈ X.gaps i, X.Tsq κU i g σ =
        X2 σ := by rw [sum_win X δ']
    rw [e1, e2]
    have := n17_mono X d ε' hκ σ
    have hN : X.n17score d ε' κ' σ = N' σ := rfl
    linarith
  -- the three moments
  have hm1 : ∑ σ, μ σ * Real.exp (3 * cU * X1 σ) ≤ Real.exp (C3 * Z) :=
    fam_moment μ hμ w hw0 hWt0 hwsum D3 hc3 (by positivity) hcU3 (mul_nonneg hC3 hZ) h3
  have hm2 : ∑ σ, μ σ * Real.exp (3 * cU * X2 σ) ≤ Real.exp (C5 * Z) :=
    fam_moment μ hμ w hw0 hWt0 hwsum D5 hc5 (by positivity) hcU5 (mul_nonneg hC5 hZ) h5
  have hm3 : ∑ σ, μ σ * Real.exp (3 * cU * N' σ) ≤ Real.exp (C17 * (Z + Yb)) := by
    have h0 : 0 ≤ 3 * cU / c17 := by positivity
    have h1 : 3 * cU / c17 ≤ 1 := by rw [div_le_one hc17]; exact hcU17
    have h := Probe2A5.sum_exp_rate_le μ hμ.1 hμ.2.le (fun σ => c17 * N' σ) h0 h1 hN17
    have e : ∀ σ, 3 * cU / c17 * (c17 * N' σ) = 3 * cU * N' σ := fun σ => by field_simp
    simp only [e] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ C17 * (Z + Yb) := mul_nonneg hC17 (add_nonneg hZ hY)
    nlinarith
  -- assemble
  set A0 := Z + Yb + Cdet * Z
  have hpt : ∀ σ, Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ) ≤
      Real.exp (cU * A0) * ((Real.exp (3 * cU * X1 σ) + Real.exp (3 * cU * X2 σ) +
        Real.exp (3 * cU * N' σ)) / 3) := by
    intro σ
    have h1 : cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ ≤
        cU * A0 + (3 * cU * X1 σ + 3 * cU * X2 σ + 3 * cU * N' σ) / 3 := by
      have := mul_le_mul_of_nonneg_left (hEU σ) hcU0.le
      linarith
    calc Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ)
        ≤ Real.exp (cU * A0 + (3 * cU * X1 σ + 3 * cU * X2 σ + 3 * cU * N' σ) / 3) :=
          Real.exp_le_exp.2 h1
      _ = Real.exp (cU * A0) * Real.exp ((3 * cU * X1 σ + 3 * cU * X2 σ + 3 * cU * N' σ) / 3) :=
          Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_third _ _ _) (Real.exp_pos _).le
  have hCmax : Real.exp (C3 * Z) + Real.exp (C5 * Z) + Real.exp (C17 * (Z + Yb)) ≤
      3 * Real.exp ((C3 + C5 + C17) * (Z + Yb)) := by
    have hZY : Z ≤ Z + Yb := by linarith
    have hZY0 : 0 ≤ Z + Yb := add_nonneg hZ hY
    have p3 := mul_nonneg hC3 hZY0
    have p5 := mul_nonneg hC5 hZY0
    have p17 := mul_nonneg hC17 hZY0
    have q3 := mul_le_mul_of_nonneg_left hZY hC3
    have q5 := mul_le_mul_of_nonneg_left hZY hC5
    have e : (C3 + C5 + C17) * (Z + Yb) = C3 * (Z + Yb) + C5 * (Z + Yb) + C17 * (Z + Yb) := by
      ring
    have a1 : Real.exp (C3 * Z) ≤ Real.exp ((C3 + C5 + C17) * (Z + Yb)) := by
      rw [Real.exp_le_exp, e]; linarith
    have a2 : Real.exp (C5 * Z) ≤ Real.exp ((C3 + C5 + C17) * (Z + Yb)) := by
      rw [Real.exp_le_exp, e]; linarith
    have a3 : Real.exp (C17 * (Z + Yb)) ≤ Real.exp ((C3 + C5 + C17) * (Z + Yb)) := by
      rw [Real.exp_le_exp, e]; linarith
    linarith
  calc ∑ σ, μ σ * Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ)
      ≤ ∑ σ, μ σ * (Real.exp (cU * A0) * ((Real.exp (3 * cU * X1 σ) + Real.exp (3 * cU * X2 σ) +
          Real.exp (3 * cU * N' σ)) / 3)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ.1 σ)
    _ = Real.exp (cU * A0) * ((∑ σ, μ σ * Real.exp (3 * cU * X1 σ) +
          ∑ σ, μ σ * Real.exp (3 * cU * X2 σ) + ∑ σ, μ σ * Real.exp (3 * cU * N' σ)) / 3) := by
        rw [← sum_add_distrib, ← sum_add_distrib, sum_div, mul_sum]
        exact sum_congr rfl fun σ _ => by ring
    _ ≤ Real.exp (cU * A0) * ((Real.exp (C3 * Z) + Real.exp (C5 * Z) +
          Real.exp (C17 * (Z + Yb))) / 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := add_le_add (add_le_add hm1 hm2) hm3
        linarith
    _ ≤ Real.exp (cU * A0) * Real.exp ((C3 + C5 + C17) * (Z + Yb)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = Real.exp (cU * A0 + (C3 + C5 + C17) * (Z + Yb)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((cU * (1 + Cdet) + (C3 + C5 + C17)) * (Z + Yb)) := by
        refine Real.exp_le_exp.2 ?_
        have : cU * A0 ≤ cU * (1 + Cdet) * (Z + Yb) := by
          have e : cU * (1 + Cdet) * (Z + Yb) = cU * A0 + cU * Cdet * Yb := by ring
          rw [e]; have : 0 ≤ cU * Cdet * Yb := by positivity
          linarith
        nlinarith

end CritFPTAS.SCStops.N
