import CritFPTAS.SCStopsLib

/-!
# scstops node `u7_dom` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u7_dom`; proved here as
`CritFPTAS.SCStops.N.u7_dom` with the verbatim type. Source `stops.md:93` (first inequality),
`:96` (span discount). Proof: `(a+b+c)² ≤ 3(a²+b²+c²)` and nonnegativity of the other parts of `ℰ_U`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset Real

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem supE_nonneg (X : Sys Ω ι Λ Y Ex P K) (i : ι) (g r : ℕ) (σ : Ω) : 0 ≤ X.supE i g r σ :=
  Real.iSup_nonneg fun _ => sq_nonneg _

theorem Tsq_nonneg (X : Sys Ω ι Λ Y Ex P K) (κU : ℝ) (i : ι) (g : ℕ) (σ : Ω) :
    0 ≤ X.Tsq κU i g σ :=
  sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (supE_nonneg X i g r σ)

theorem n17score_nonneg [Fintype ι] (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (b₀ κ' : ℝ) (σ : Ω) :
    0 ≤ X.n17score d b₀ κ' σ :=
  sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le
        (add_nonneg (sq_nonneg _) (abs_nonneg _))))

theorem u7_dom [Fintype ι] [Fintype Λ] [Fintype Ex] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
    (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ) (hZ : 0 ≤ Z) (hY : 0 ≤ Yb) (σ : Ω) :
    Z + Yb + ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * X.dprime CB M Nst β κ κ₁ κU i σ ^ 2 ≤
      3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  have hpt : ∀ i, X.dprime CB M Nst β κ κ₁ κU i σ ^ 2 ≤
      3 * (X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ + X.bstar i ^ 2 +
        X.extra i ^ 2) := by
    intro i
    have hT : 0 ≤ ∑ g ∈ X.gaps i, X.Tsq κU i g σ := sum_nonneg fun g _ => Tsq_nonneg X κU i g σ
    have hs : Real.sqrt (∑ g ∈ X.gaps i, X.Tsq κU i g σ) ^ 2 = ∑ g ∈ X.gaps i, X.Tsq κU i g σ :=
      Real.sq_sqrt hT
    have hb : |X.bstar i| ^ 2 = X.bstar i ^ 2 := sq_abs _
    unfold Sys.dprime
    nlinarith [sq_nonneg (X.dsc CB M Nst β κ κ₁ i σ - Real.sqrt (∑ g ∈ X.gaps i, X.Tsq κU i g σ)),
      sq_nonneg (X.dsc CB M Nst β κ κ₁ i σ - |X.bstar i|),
      sq_nonneg (Real.sqrt (∑ g ∈ X.gaps i, X.Tsq κU i g σ) - |X.bstar i|), sq_nonneg (X.extra i)]
  have hsum : ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) * X.dprime CB M Nst β κ κ₁ κU i σ ^ 2 ≤
      3 * ∑ i, Real.exp (-(δ' * X.spanK (X.win i))) *
        (X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ + X.bstar i ^ 2 +
          X.extra i ^ 2) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (hpt i) (Real.exp_pos (-(δ' * X.spanK (X.win i)))).le
      linarith
  have hn := n17score_nonneg X d ε' κ'' σ
  unfold Sys.EU
  linarith

end CritFPTAS.SCStops.N
