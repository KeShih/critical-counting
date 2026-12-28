import CritFPTAS.SCStopsLib
import CritFPTAS.SCStopsN_u1_diff
import CritFPTAS.SCStopsN_u6_diff
import CritFPTAS.SCStopsN_u3_path
import CritFPTAS.SCStopsN_u3_low
import CritFPTAS.SCStopsN_u3_high
import CritFPTAS.SCStopsN_u5_static
import CritFPTAS.SCStopsN_u5_dyn
import CritFPTAS.SCStopsN_m3_weight
import CritFPTAS.SCStopsN_m3_sum
import CritFPTAS.SCStopsN_u7_dom
import CritFPTAS.SCStopsN_u7_moment

/-!
# SC-STOPS: final assembly (`SCStopsFinal`)

Restates the 11 frozen nodes of `SCStopsNodes.lean` verbatim (each proved from its `SCStopsN_*.lean`
proof) and all frozen targets of `SCStops.lean` verbatim with their frozen proofs. Imports no
skeleton or `*Nodes*` module. Design log: `reports/SCSTOPS-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real
open CritFPTAS.Probe3LEVELS (ind)

namespace CritFPTAS.SCStops

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- **Node U1-DIFF** (`stops.md:12, 17`: the second bound of (U1), by telescoping one input at a
time on the regular box). -/
theorem u1_diff [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (Ce eps lo hi : ℝ)
    (hrep : X.RepU1 CB M Nst) (hloc : X.LocU1 CB) (hbox : X.BoxU1 CB M Nst lo hi)
    (hlip : X.LipU1 d CB Ce eps lo hi) : X.U1Diff d CB M Nst Ce eps := by
  exact N.u1_diff X d CB M Nst Ce eps lo hi hrep hloc hbox hlip

/-- **Node U6-DIFF** (`stops.md:65, 73`: "Telescope the displayed product and the regular transfer
product `Q_a` as for (U1)"). -/
theorem u6_diff [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d A0 : ℕ) (Ce eps lo hi : ℝ)
    (hrep : X.RepU6 A0) (hloc : X.LocU6) (hbox : X.BoxU6 A0 lo hi)
    (hlip : X.LipU6 d Ce eps lo hi) : X.U6Diff d A0 Ce eps := by
  exact N.u6_diff X d A0 Ce eps lo hi hrep hloc hbox hlip

/-- **Node U3-PATH** (`stops.md:38`, `:42` "the low term can be nonzero only when `F_i < N_g`" and
"supplies the remaining squared score by weighted Cauchy–Schwarz with `2κ < κ₁`"): the pathwise
bound of (U3). -/
theorem u3_path [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (Ce eps β κ κ₁ : ℝ)
    (hβ : 0 ≤ β) (hκ : 2 * κ < κ₁) (hK6 : X.K6Bd d Ce eps) (hU1 : X.U1Diff d CB M Nst Ce eps)
    (Γ : Λ) (σ : Ω) :
    |X.Clo CB M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
        Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ| ≤
      Bm d Ce eps (X.m Γ) * Real.exp (β * X.m Γ) * X.dsc CB M Nst β κ κ₁ (X.slot Γ) σ := by
  exact N.u3_path X d CB M Nst Ce eps β κ κ₁ hβ hκ hK6 hU1 Γ σ

/-- **Node U3-LOW** (`stops.md:42`: "its squared score may use `CΣ_m e^{-2βm}1{F_i < N_{1+m+C_B}}`.
This sums to `CZ` by (N5) with `b₊M < β`"): deterministic. -/
theorem u3_low (CB M Nst : ℕ) (β bp C5 : ℝ) (hβ : 0 ≤ β) (hbp : bp * M < β) (hC5 : 0 ≤ C5) :
    ∃ Clow : ℝ, 0 ≤ Clow ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι)
        (Z : ℝ), 0 ≤ Z → X.FCount I bp C5 Z → ∑ i ∈ I, X.dlo CB M Nst β i ^ 2 ≤ Clow * Z := by
  exact N.u3_low CB M Nst β bp C5 hβ hbp hC5

/-- **Node U3-HIGH** (`stops.md:42`: "By (N15) and the triangle inequality through `H_i`, the sum of
`e^{κ₁r}L²_{ig,r}` over `i, g, r` with `r ≥ N_g` has log exponential moment bounded by `CZ` at a
small fixed rate. Indeed the `e^{Cg}` factors were allowed in that proof and `|E_i(r)|` also bounds
its square up to a constant"). -/
theorem u3_high (CB M Nst : ℕ) (κ₁ κN C15 Cg Cobs : ℝ) (hM : 1 ≤ M) (hκ₁ : 0 ≤ κ₁)
    (hκ₁N : κ₁ < κN / 4) (hCg : 0 ≤ Cg) (hMCg : 4 * Cg ≤ M * κN) (hC15 : 0 ≤ C15)
    (hCobs : 0 ≤ Cobs) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K)
        (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.TUnit → X.ObsCard Cobs Cg →
        X.N15Iface M Nst I X.obs μ C15 Cg κN Z →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, X.hiSq CB M Nst κ₁ i σ) ≤ Real.exp (C * Z) := by
  exact N.u3_high CB M Nst κ₁ κN C15 Cg Cobs hM hκ₁ hκ₁N hCg hMCg hC15 hCobs

/-- **Node U5-STATIC** (`stops.md:73` "For all depths the static bound in (U5) follows from (K5)";
WB-stops F1: `(1−α(1−ω)) log d ≤ ε`). -/
theorem u5_static (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (Ce eps CK α ω : ℝ) (hd : 1 ≤ d)
    (hCK : 0 ≤ CK) (hCKe : CK ≤ Ce) (hω : (1 - α * (1 - ω)) * Real.log d ≤ eps)
    (hK5 : X.K5Bd d CK α ω) :
    ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g := by
  exact N.u5_static X d Ce eps CK α ω hd hCK hCKe hω hK5

/-- **Node U5-DYN** (`stops.md:75–83`: the four ranges `r < A(1+g)`, `ρ_i < r/M₁`, the moderated gap
with (N9′) "applied to scaled changes `d^{-g}S_i`", and `r ≥ N_g` by (N15) with (U6); "These choices
allow a small fixed positive `κ` in (U5) by summation and entropy duality"). -/
theorem u5_dyn (d A0 M Nst M1 : ℕ) (Ce eps b Crho CJ C9 c1 c2 C15 Cg κN : ℝ) (hd : 2 ≤ d)
    (hA0 : 1 ≤ A0) (hA0M : A0 ≤ M) (hM1 : 1 ≤ M1) (hCe : 0 ≤ Ce) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hbA : b * A0 + 2 * eps < 2 * Real.log d) (hbM : b * M / M1 + 2 * eps < 2 * Real.log d)
    (hbc : b < c1) (hc2 : 0 < c2) (hεA : 2 * eps / A0 < min (c1 - b) c2) (hκN : 0 < κN)
    (hCg : 0 ≤ Cg) (hMCg : 2 * Cg ≤ M * κN) (hCrho : 0 ≤ Crho) (hCJ : 0 ≤ CJ) (hC9 : 0 ≤ C9)
    (hC15 : 0 ≤ C15) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Ex] [Nonempty Ex] [DecidableEq Y]
        (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.TUnit → X.EllOK M Nst → X.JCard CJ →
        (∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g) →
        X.U6Diff d A0 Ce eps → X.RhoCount I b Crho Z → X.N9pIface d A0 M Nst M1 I μ C9 c1 c2 →
        X.N15Iface M Nst I X.presU5 μ C15 Cg κN Z → X.GapsPos →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤
          Real.exp (C * Z) := by
  exact Sys.u5_dyn_proof d A0 M Nst M1 Ce eps b Crho CJ C9 c1 c2 C15 Cg κN hd hA0 hA0M hM1 hCe
    heps hb hbA hbM hbc hc2 hεA hκN hCg hMCg hCrho hCJ hC9 hC15

/-- **Node M3-WEIGHT** (`ties.md:50` "A scalar with no outgoing arrow has weight at most
`W_{i,h,j}`"; `stops.md:87–91`, `:96` "a changed forecast adds `Cb_i^*` to `W_i`"): through (N16),
root `n16_telescope`. -/
theorem m3_weight [Fintype ι] (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (Kw Cb δW : ℝ) (hKw : 1 ≤ Kw)
    (hδW : 0 ≤ δW) (hZ10 : X.Z10Scal d Cb) (hℓ : X.EllROK) :
    ∀ i σ, |X.scal i σ| ≤ X.Wpr d Kw Cb δW i σ := by
  exact N.m3_weight X d Kw Cb δW hKw hδW hZ10 hℓ

/-- **Node M3-SUM** (`stops.md:91` "(M3) holds"; A5-VERDICT §2 "`W² ≤ C(B² + J² + Σ_r e^{κ″r}(|A|² +
|E|)) + C(b*)²`, using `|E| ≤ 1` and `2δ_W + ε ≤ κ″`"; `ties.md:52`); window padding `Cpad`
(`levels.md:27`) costs the factor `e^{ε′C_pad}`. -/
theorem m3_sum (Kw Cb δW δ' ε' κ'' : ℝ) (Kmult Cpad : ℕ) (hKw : 0 ≤ Kw) (hδW : 0 ≤ δW)
    (hδκ : 2 * δW < κ'') (hδ' : δ' ≤ ε') (hε' : 0 ≤ ε') :
    ∃ CM3 : ℝ, 0 ≤ CM3 ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Fintype P]
        [Fintype K] [DecidableEq P] [DecidableEq K] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
        (β κ κ₁ κU Z Yb : ℝ),
        0 ≤ Z → 0 ≤ Yb → X.TrUnit → X.SpanLe Cpad → X.MultBd Kmult →
        ∀ σ, Z + ∑ p, ∑ k, Real.exp (-(ε' * X.spanK k)) * X.Wfam d Kw Cb δW p k σ ^ 2 ≤
          CM3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  exact N.m3_sum Kw Cb δW δ' ε' κ'' Kmult Cpad hKw hδW hδκ hδ' hε'

/-- **Node U7-DOM** (`stops.md:93`, first inequality: `Z + 𝒴 + Σ_i (d′_i)² ≤ Cℰ`, with the span
discount of `stops.md:96`). -/
theorem u7_dom [Fintype ι] [Fintype Λ] [Fintype Ex] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
    (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ) (hZ : 0 ≤ Z) (hY : 0 ≤ Yb) (σ : Ω) :
    Z + Yb + ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * X.dprime CB M Nst β κ κ₁ κU i σ ^ 2 ≤
      3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  exact N.u7_dom X d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb hZ hY σ

/-- **Node U7-MOMENT** (`stops.md:93`, second inequality; `:96` "Apply Cauchy–Schwarz in `r`, then
(N17), (U3), (U5), (Z2) and Hölder across fixed multiplicities or with weights proportional to the
span discounts"). -/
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
  exact N.u7_moment c3 C3 c5 C5 c17 C17 CZ2 Cx ηx δ' c0 hc3 hC3 hc5 hC5 hc17 hC17 hCZ2 hCx hηx hηδ

end Sys

end CritFPTAS.SCStops

namespace CritFPTAS.SCStops

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- **Target (U1)** (`stops.md:9–17`). -/
theorem u1 [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (Ce eps lo hi : ℝ)
    (h : X.U1In d CB M Nst Ce eps lo hi) :
    X.K6Bd d Ce eps ∧ X.U1Diff d CB M Nst Ce eps :=
  ⟨h.1, X.u1_diff d CB M Nst Ce eps lo hi h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

/-- **Target (U6)** (`stops.md:63–73`). -/
theorem u6 [DecidableEq Y] (X : Sys Ω ι Λ Y Ex P K) (d A0 : ℕ) (Ce eps lo hi : ℝ)
    (h : X.U6In d A0 Ce eps lo hi) : X.U6Diff d A0 Ce eps :=
  X.u6_diff d A0 Ce eps lo hi h.1 h.2.1 h.2.2.1 h.2.2.2

theorem hiSq_nonneg [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (CB M Nst : ℕ) (κ₁ : ℝ) (i : ι)
    (σ : Ω) : 0 ≤ X.hiSq CB M Nst κ₁ i σ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- `d_i² ≤ 2 d_lo² + 2 cKap² hiSq`. -/
theorem dsc_sq_le [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (CB M Nst : ℕ) (β κ κ₁ : ℝ) (i : ι)
    (σ : Ω) :
    X.dsc CB M Nst β κ κ₁ i σ ^ 2 ≤
      2 * X.dlo CB M Nst β i ^ 2 + 2 * cKap κ κ₁ ^ 2 * X.hiSq CB M Nst κ₁ i σ := by
  have h1 : X.dhi CB M Nst κ κ₁ i σ ^ 2 = cKap κ κ₁ ^ 2 * X.hiSq CB M Nst κ₁ i σ := by
    unfold dhi; rw [mul_pow, Real.sq_sqrt (X.hiSq_nonneg CB M Nst κ₁ i σ)]
  unfold dsc
  nlinarith [sq_nonneg (X.dlo CB M Nst β i - X.dhi CB M Nst κ κ₁ i σ)]

end Sys

/-- **Target (U3), pathwise half** (`stops.md:38`) = `u3_path`. -/
theorem u3path (d : ℕ) : U3PathStmt d := by
  intro CB M Nst Ce eps β κ κ₁ hβ hκκ Ω ι Λ Y Ex P K _ _ X hK6 hU1 Γ σ
  exact X.u3_path d CB M Nst Ce eps β κ κ₁ hβ hκκ hK6 hU1 Γ σ

/-- **Target (U3), moment half** (`stops.md:40–42`), assembled from `u3_low`, `u3_high`. -/
theorem u3mom : U3MomStmt := by
  intro CB M Nst β κ κ₁ Cobs Cg bp C5 C15 κN hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15
  obtain ⟨Clow, hClow, hlow⟩ := Sys.u3_low CB M Nst β bp C5 hβ hbp hC5
  obtain ⟨ch, Ch, hch, hCh, hhigh⟩ :=
    Sys.u3_high CB M Nst κ₁ κN C15 Cg Cobs hM (by linarith) hκN hCg hMCg hC15 hCobs
  set K2 := 2 * cKap κ κ₁ ^ 2 + 1 with hK2
  have hK2pos : 0 < K2 := by positivity
  refine ⟨ch / K2, 2 * (ch / K2) * Clow + Ch, by positivity, by positivity, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ μ X I Z hμ hZ hU3
  obtain ⟨hT, hO, hF, hN15⟩ := hU3
  have hlowI := hlow X I Z hZ hF
  have hhighI := hhigh μ X I Z hμ hZ hT hO hN15
  set c := ch / K2 with hc
  set H : Ω → ℝ := fun σ => ∑ i ∈ I, X.hiSq CB M Nst κ₁ i σ with hH
  have hpt : ∀ σ, c * ∑ i ∈ I, X.dsc CB M Nst β κ κ₁ i σ ^ 2 ≤
      2 * c * Clow * Z + (2 * cKap κ κ₁ ^ 2 / K2) * (ch * H σ) := by
    intro σ
    have h1 : ∑ i ∈ I, X.dsc CB M Nst β κ κ₁ i σ ^ 2 ≤
        2 * ∑ i ∈ I, X.dlo CB M Nst β i ^ 2 + 2 * cKap κ κ₁ ^ 2 * H σ := by
      rw [hH, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => X.dsc_sq_le CB M Nst β κ κ₁ i σ
    have hc0 : 0 ≤ c := by positivity
    have e : (2 * cKap κ κ₁ ^ 2 / K2) * (ch * H σ) = c * (2 * cKap κ κ₁ ^ 2 * H σ) := by
      rw [hc]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left hlowI hc0]
  have hθ0 : 0 ≤ 2 * cKap κ κ₁ ^ 2 / K2 := by positivity
  have hθ1 : 2 * cKap κ κ₁ ^ 2 / K2 ≤ 1 := by rw [div_le_one hK2pos]; linarith
  have hrate := Probe2A5.sum_exp_rate_le μ hμ.1 hμ.2.le (fun σ => ch * H σ) hθ0 hθ1 hhighI
  calc ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, X.dsc CB M Nst β κ κ₁ i σ ^ 2)
      ≤ ∑ σ, μ σ * (Real.exp (2 * c * Clow * Z) *
          Real.exp ((2 * cKap κ κ₁ ^ 2 / K2) * (ch * H σ))) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 σ)
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hpt σ)
    _ = Real.exp (2 * c * Clow * Z) *
          ∑ σ, μ σ * Real.exp ((2 * cKap κ κ₁ ^ 2 / K2) * (ch * H σ)) := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ Real.exp (2 * c * Clow * Z) * Real.exp ((2 * cKap κ κ₁ ^ 2 / K2) * (Ch * Z)) :=
        mul_le_mul_of_nonneg_left hrate (Real.exp_pos _).le
    _ ≤ Real.exp (2 * c * Clow * Z) * Real.exp (Ch * Z) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have : 0 ≤ Ch * Z := mul_nonneg hCh hZ
        nlinarith
    _ = Real.exp ((2 * c * Clow + Ch) * Z) := by rw [← Real.exp_add]; ring_nf

/-- **Target (U3)** (`stops.md:36–42`), both halves: `u3path` and `u3mom`. -/
theorem u3 (d : ℕ) : U3Stmt d := by
  intro CB M Nst Ce eps β κ κ₁ Cobs Cg bp C5 C15 κN hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15
  obtain ⟨c, C, hc, hC, hmom⟩ :=
    u3mom CB M Nst β κ κ₁ Cobs Cg bp C5 C15 κN hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ μ X I Z hμ hZ hK6 hU1 hU3
  exact ⟨u3path d CB M Nst Ce eps β κ κ₁ hβ hκκ X hK6 hU1, hmom μ X I Z hμ hZ hU3⟩

/-- **Target (U5), static bound** (`stops.md:55, 73`) = `u5_static`. -/
theorem u5static (d : ℕ) : U5StaticStmt d := by
  intro Ce eps CK α ω hd hCK hCKe hω Ω ι Λ Y Ex P K _ X hK5
  have hst := X.u5_static d Ce eps CK α ω hd hCK hCKe hω hK5
  exact ⟨hst, fun i g hg σ e => hst i g hg _ σ e⟩

/-- **Target (U5)** (`stops.md:53–83`), assembled from `u5_static`, `u6_diff`, `u5_dyn`. -/
theorem u5 (d : ℕ) : U5Stmt d := by
  intro A0 M Nst M1 Ce eps CK α ω lo hi CJ b Crho C9 c1 c2 C15 Cg κN hd hA0 hA0M hM1 heps hCK
    hCKe hω hb hbA hbM hbc hc2 hεA hκN hCg hMCg hCrho hCJ hC9 hC15
  obtain ⟨κ₀, hκ₀, hdyn⟩ := Sys.u5_dyn d A0 M Nst M1 Ce eps b Crho CJ C9 c1 c2 C15 Cg κN hd hA0
    hA0M hM1 (hCK.trans hCKe) heps hb hbA hbM hbc hc2 hεA hκN hCg hMCg hCrho hCJ hC9 hC15
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  obtain ⟨c, C, hc, hC, hmom⟩ := hdyn κU hκU hκUle
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ μ X I Z hμ hZ hU6 hU5
  obtain ⟨hK5, hE, hT, hJ, hρ, hN9, hN15, hG⟩ := hU5
  have hst := X.u5_static d Ce eps CK α ω (by omega) hCK hCKe hω hK5
  have h6 := X.u6 d A0 Ce eps lo hi hU6
  exact ⟨fun i g hg σ e => hst i g hg _ σ e, hmom μ X I Z hμ hZ hT hE hJ hst h6 hρ hN9 hN15 hG⟩

/-- **(U7)+(M3) from the per-family moments** (`stops.md:91–96`): assembled from `m3_weight`,
`m3_sum`, `u7_dom`, `u7_moment`. -/
theorem u7m3_core (Kw Cb δW δ' ε' κ'' : ℝ) (Kmult c0 : ℕ) (c3 C3 c5 C5 c17 C17 CZ2 Cx ηx : ℝ)
    (hKw : 1 ≤ Kw) (hδW : 0 ≤ δW) (hδκ : 2 * δW < κ'') (hδ'0 : 0 < δ') (hδ' : δ' ≤ ε')
    (hc3 : 0 < c3) (hC3 : 0 ≤ C3) (hc5 : 0 < c5) (hC5 : 0 ≤ C5) (hc17 : 0 < c17)
    (hC17 : 0 ≤ C17) (hCZ2 : 0 ≤ CZ2) (hCx : 0 ≤ Cx) (hηx : 0 ≤ ηx) (hηδ : ηx < δ') :
    ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 ≤ CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Fintype P]
        [Fintype K] [DecidableEq P] [DecidableEq K] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K)
        (d CB M Nst : ℕ) (β κ κ₁ κU κ' Z Yb : ℝ),
        IsProb μ → 0 ≤ Z → 0 ≤ Yb → κ'' ≤ κ' → X.M3In d Cb Kmult c0 →
        X.U7In d μ ε' κ' c17 C17 CZ2 Cx ηx Z Yb →
        (∀ k, ∑ σ, μ σ * Real.exp (c3 * ∑ i ∈ univ.filter (fun i => X.win i = k),
          X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤ Real.exp (C3 * Z)) →
        (∀ k, ∑ σ, μ σ * Real.exp (c5 * ∑ i ∈ univ.filter (fun i => X.win i = k),
          ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤ Real.exp (C5 * Z)) →
        X.U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW μ Z Yb cU CU CM3 CU7 := by
  obtain ⟨CM3, hCM3, hsum⟩ :=
    Sys.m3_sum Kw Cb δW δ' ε' κ'' Kmult c0 (by linarith) hδW hδκ hδ' (by linarith)
  obtain ⟨cU, CU, hcU, hCU, hmom⟩ :=
    Sys.u7_moment c3 C3 c5 C5 c17 C17 CZ2 Cx ηx δ' c0 hc3 hC3 hc5 hC5 hc17 hC17 hCZ2 hCx hηx hηδ
  refine ⟨cU, CU, CM3, 3, hcU, hCU, hCM3, by norm_num, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ _ _ μ X d CB M Nst β κ κ₁ κU κ' Z Yb hμ hZ hY hκ' hM3 hU7
    h3 h5
  obtain ⟨hZ10, hℓ, hT, hS, hmult, hoff⟩ := hM3
  exact ⟨X.m3_weight d Kw Cb δW hKw hδW hZ10 hℓ,
    hsum X d CB M Nst β κ κ₁ κU Z Yb hZ hY hT hS hmult,
    fun σ => X.u7_dom d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb hZ hY σ,
    hmom μ X d CB M Nst β κ κ₁ κU ε' κ'' κ' Z Yb hμ hZ hY hκ' hoff h3 h5 hU7⟩

/-- **The export (U7)+(M3)** (`stops.md:91–96`), assembled from `u3mom`, `u5`, `u7m3_core`; no (U1)
input (repair P1), `C_U + 1 > 0` (repair P4, free since `Z + 𝒴 ≥ 0`). -/
theorem u7m3 (d : ℕ) : U7M3Stmt d := by
  intro CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN CK α ω CJ b Crho C9 c1 c2 Kw Cb
    δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0 hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd
    hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0
    hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  obtain ⟨c3, C3, hc3, hC3, hU3⟩ :=
    u3mom CB M Nst β κ κ₁ Cobs Cg bp C5 C15 κN hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15
  have hκNpos : 0 < κN := by linarith
  obtain ⟨κ₀, hκ₀, hU5⟩ := u5 d A0 M Nst M1 Ce eps CK α ω lo hi CJ b Crho C9 c1 c2 C15 Cg κN hd
    hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM hbc hc2 hεA hκNpos hCg (by linarith) hCrho hCJ hC9
    hC15
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  obtain ⟨c5, C5', hc5, hC5', hU5'⟩ := hU5 κU hκU hκUle
  obtain ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, hcore⟩ :=
    u7m3_core Kw Cb δW δ' ε' κ'' Kmult c0 c3 C3 c5 C5' c17 C17 CZ2 Cx ηx hKw hδW hδκ hδ'0 hδ'
      hc3 hC3 hc5 hC5' hc17 hC17 hCZ2 hCx hηx hηδ
  refine ⟨cU, CU + 1, CM3, CU7, hcU, by linarith, hCM3, hCU7, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ _ _ _ _ μ X Z Yb hμ hZ hY hU6 hU3k hU5k hM3 hU7
  have hc := hcore μ X d CB M Nst β κ κ₁ κU κ' Z Yb hμ hZ hY hκ'' hM3 hU7
    (fun k => hU3 μ X _ Z hμ hZ (hU3k k)) (fun k => (hU5' μ X _ Z hμ hZ hU6 (hU5k k)).2)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
  calc ∑ σ, μ σ * Real.exp (cU * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ)
      ≤ Real.exp (CU * (Z + Yb)) := hc.2.2.2
    _ ≤ Real.exp ((CU + 1) * (Z + Yb)) := by
        apply Real.exp_le_exp.2; nlinarith

end CritFPTAS.SCStops
