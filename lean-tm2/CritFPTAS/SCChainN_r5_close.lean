import CritFPTAS.SCChainDefs
import CritFPTAS.CompT4Lemmas
import CritFPTAS.SCInterpN_i7_glue
import CritFPTAS.SCSparseN_fw_aff
import CritFPTAS.ScaleDampCycle
import CritFPTAS.ScaleDampNeg

/-!
# SC-CHAIN node 20 `r5_close` (§4.3 KL closure, `proof/chain.md:154–166`)

Proves `CritFPTAS.SCChain.N.r5_close_proof`, the frozen statement of `r5_close`
(`SCChainNodes.lean:117`, `R5CloseStmt` at `SCChainDefs.lean:920`), from its frozen hypotheses.

Structure.
* §1 Abstract change of measure on a finite probability `p` with density `J/N`: Jensen,
  Donsker–Varadhan, the normalization bound `|log N| ≤ C Z₀` (`chain.md:156–158`), the fixed
  `(1 + τ₀)` density moment by self-improvement (`chain.md:160–164`) and Hölder-type transfer of a
  neutral exponential moment to the active law (pointwise case split instead of Hölder).
* §2 Model bridges: `ν` is a probability, `E_ν F_ω = F_{∅,∅}` (from `FwCondStmt` at `D` and at `∅`),
  so `E_ν μ = μ(∅,∅)` (real), which links `(R6)` to the `(I7)` budget; the reciprocal bound via
  `Hlab` at `p₀` (`AuxGraphIdStmt`, `I4NeutralStmt`, `dampU_bounds`); charges for `log Φ` and `R_t`.
* §3 Assembly.

Reused (imports): `SCInterp.N.i7_glue_proof` (neutral score moment from (S3)+(P3)),
`SCSparse.fw_cl_one`, `CompT4.nuExp_eq_hcE`, `CompT4.card_sdiff_le_bStar`,
`CompT4.dampCharge_nonneg`, `CompT4.biasCharge_nonneg`, `SCForest.isCharge_add`,
`DirectedProblem.dampU_bounds`, `DirectedProblem.sdl_expmom`, `bareCycle_unif_proof`,
`CritTree.sum_mass`, `SCClock.Zw_pos`, `SCClock.hcE_const`. The three `conj_*` lemmas are restated
from the private lemmas of `SCInterpN_i9_log.lean:229–259`; `r5c_indepSets_GS` from
`SCStaticN_transport.lean:168` (that module is not in the build).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-! ## §1. Abstract change of measure -/

section abstract

variable {ι : Type*} {s : Finset ι}

/-- Finite Jensen for `exp` (`convexOn_exp`). -/
lemma r5c_jensen {q g : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1) :
    Real.exp (∑ i ∈ s, q i * g i) ≤ ∑ i ∈ s, q i * Real.exp (g i) := by
  have h := convexOn_exp.map_sum_le hq hq1 (fun i _ => Set.mem_univ (g i))
  simpa only [smul_eq_mul] using h

/-- Jensen in the form `E_q e^g ≤ e^K ⇒ E_q g ≤ K`. -/
lemma r5c_jensen_le {q g : ι → ℝ} {K : ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (h : ∑ i ∈ s, q i * Real.exp (g i) ≤ Real.exp K) : ∑ i ∈ s, q i * g i ≤ K :=
  Real.exp_le_exp.1 ((r5c_jensen hq hq1).trans h)

/-- `log x ≤ y` gives `x ≤ e^y` (trivial when `x ≤ 0`). -/
lemma r5c_le_exp_of_log_le {x y : ℝ} (h : Real.log x ≤ y) : x ≤ Real.exp y := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · exact (Real.log_le_iff_le_exp hx).1 h

/-- `e^{a x} ≤ 1 + e^{b x}` for `0 ≤ a ≤ b`. -/
lemma r5c_exp_le_one_add {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (a * x) ≤ 1 + Real.exp (b * x) := by
  rcases le_or_gt 0 x with hx | hx
  · have : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx
    linarith [Real.exp_le_exp.2 this, Real.exp_pos (b * x)]
  · have : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx.le
    have h1 : Real.exp (a * x) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 this
    linarith [Real.exp_pos (b * x)]

/-- AM–GM `e^{a+b} ≤ (e^{2a} + e^{2b})/2`. -/
lemma r5c_exp_add_le (a b : ℝ) :
    Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  rw [Real.exp_add]
  have e1 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [e1, e2]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

/-- Pointwise splitting `e^{ℓ+s} ≤ e^{-L} e^{(1+τ)ℓ} + e^{L/τ} e^{s(1+τ)/τ}` (replaces Hölder). -/
lemma r5c_split (τ L ℓ s : ℝ) (hτ : 0 < τ) :
    Real.exp (ℓ + s) ≤
      Real.exp (-L) * Real.exp (ℓ * (1 + τ)) + Real.exp (L / τ) * Real.exp (s * (1 + τ) / τ) := by
  rw [← Real.exp_add, ← Real.exp_add]
  by_cases h : s ≤ τ * ℓ - L
  · have : ℓ + s ≤ -L + ℓ * (1 + τ) := by nlinarith
    have := Real.exp_le_exp.2 this
    linarith [Real.exp_pos (L / τ + s * (1 + τ) / τ)]
  · push Not at h
    have : ℓ + s ≤ L / τ + s * (1 + τ) / τ := by
      rw [← add_div, le_div_iff₀ hτ]
      nlinarith
    have := Real.exp_le_exp.2 this
    linarith [Real.exp_pos (-L + ℓ * (1 + τ))]

/-- Pointwise density step (`chain.md:160–164`): `r^{1+τ}` against `(R8)`, `(S3)` exponents. -/
lemma r5c_dens_pt {r Mi Bi C9 η τ c8 c' KN : ℝ} (hr : 0 < r) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hC9 : 0 ≤ C9) (hη0 : 0 ≤ η) (hτC : 2 * τ * C9 ≤ c8) (hη4 : 4 * η ≤ c') (hB0 : 0 ≤ Bi)
    (hl : Real.log r ≤ C9 * Mi + η * Bi + KN) :
    r ^ (1 + τ) ≤ Real.exp (τ * KN) / 2 * (r + r * Real.exp (c8 * Mi)) + r ^ (1 + τ) / 2 +
      Real.exp (τ * KN) * Real.exp KN / 2 * Real.exp (c' * Bi) := by
  set ℓ := Real.log r
  have hrexp : Real.exp ℓ = r := Real.exp_log hr
  have hrp : r ^ (1 + τ) = Real.exp (ℓ * (1 + τ)) := Real.rpow_def_of_pos hr _
  set E := Real.exp (τ * KN)
  have hE : 0 < E := Real.exp_pos _
  -- `r^{1+τ} = r e^{τℓ}` and `e^{τℓ} ≤ E e^{τC₉M + τηB}`
  have h1 : r ^ (1 + τ) = r * Real.exp (τ * ℓ) := by
    rw [hrp]
    conv_rhs => rw [← hrexp, ← Real.exp_add]
    congr 1; ring
  have h2 : Real.exp (τ * ℓ) ≤ E * Real.exp (τ * C9 * Mi + τ * η * Bi) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have h3 := r5c_exp_add_le (τ * C9 * Mi) (τ * η * Bi)
  have h4 : Real.exp (2 * (τ * C9 * Mi)) ≤ 1 + Real.exp (c8 * Mi) := by
    have := r5c_exp_le_one_add (x := Mi) (by positivity : (0 : ℝ) ≤ 2 * τ * C9) hτC
    convert this using 2; ring
  -- `r e^{2τηB} ≤ E⁻¹ r^{1+τ} + e^{KN} e^{c'B}`
  have h5 : r * Real.exp (2 * (τ * η * Bi)) ≤
      E⁻¹ * r ^ (1 + τ) + Real.exp KN * Real.exp (c' * Bi) := by
    have hs := r5c_split τ (τ * KN) ℓ (2 * (τ * η * Bi)) hτ0
    rw [Real.exp_add, hrexp, Real.exp_neg, ← hrp] at hs
    refine hs.trans (add_le_add le_rfl ?_)
    have e : τ * KN / τ = KN := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have : 2 * (τ * η * Bi) * (1 + τ) / τ = 2 * (1 + τ) * η * Bi := by field_simp
    rw [this]
    have : 2 * (1 + τ) * η ≤ c' := by nlinarith
    nlinarith
  have hEinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  calc r ^ (1 + τ) = r * Real.exp (τ * ℓ) := h1
    _ ≤ r * (E * ((Real.exp (2 * (τ * C9 * Mi)) + Real.exp (2 * (τ * η * Bi))) / 2)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hr.le
        exact mul_le_mul_of_nonneg_left h3 hE.le
    _ = E / 2 * (r * Real.exp (2 * (τ * C9 * Mi))) + E / 2 * (r * Real.exp (2 * (τ * η * Bi))) := by
        ring
    _ ≤ E / 2 * (r * (1 + Real.exp (c8 * Mi))) +
          E / 2 * (E⁻¹ * r ^ (1 + τ) + Real.exp KN * Real.exp (c' * Bi)) := by
        gcongr
    _ = E / 2 * (r + r * Real.exp (c8 * Mi)) + (E * E⁻¹) * r ^ (1 + τ) / 2 +
          E * Real.exp KN / 2 * Real.exp (c' * Bi) := by ring
    _ = _ := by rw [hEinv, one_mul]

/-- Pointwise transfer to the active law: `r e^{c_A A} ≤ r^{1+τ} + e^{c_N A}`. -/
lemma r5c_act_pt {r A τ cA cN : ℝ} (hr : 0 < r) (hτ0 : 0 < τ) (hA : 0 ≤ A)
    (hc : cA * (1 + τ) / τ ≤ cN) :
    r * Real.exp (cA * A) ≤ r ^ (1 + τ) + Real.exp (cN * A) := by
  have hs := r5c_split τ 0 (Real.log r) (cA * A) hτ0
  rw [Real.exp_add, Real.exp_log hr, neg_zero, Real.exp_zero, one_mul, zero_div, Real.exp_zero,
    one_mul, ← Real.rpow_def_of_pos hr] at hs
  refine hs.trans (add_le_add le_rfl (Real.exp_le_exp.2 ?_))
  have : cA * A * (1 + τ) / τ = (cA * (1 + τ) / τ) * A := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hc hA

variable {p J B M : ι → ℝ} {N : ℝ}

/-- The active weights `q = p J / N` form a probability. -/
lemma r5c_q (hp : ∀ i ∈ s, 0 ≤ p i) (hJ : ∀ i ∈ s, 0 < J i) (hN : N = ∑ i ∈ s, p i * J i)
    (hN0 : 0 < N) :
    (∀ i ∈ s, 0 ≤ p i * J i / N) ∧ ∑ i ∈ s, p i * J i / N = 1 := by
  refine ⟨fun i hi => div_nonneg (mul_nonneg (hp i hi) (hJ i hi).le) hN0.le, ?_⟩
  rw [← sum_div, ← hN, div_self hN0.ne']

/-- **Normalization** (`chain.md:156–158`): DV with `(S3)`, Jensen with `(R8)`, `(R9)`, negative part. -/
lemma r5c_logN (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hJ : ∀ i ∈ s, 0 < J i)
    (hN : N = ∑ i ∈ s, p i * J i) (hN0 : 0 < N) (hB0 : ∀ i ∈ s, 0 ≤ B i)
    {c' c8 C9 η K3 K8 Kn : ℝ} (hc8 : 0 < c8) (hC9 : 0 ≤ C9)
    (hη : 2 * η ≤ c') (hK3 : 0 ≤ K3) (hK8 : 0 ≤ K8) (hKn : 0 ≤ Kn)
    (hB : ∑ i ∈ s, p i * Real.exp (c' * B i) ≤ Real.exp K3)
    (hM : (∑ i ∈ s, p i * (J i * Real.exp (c8 * M i))) / N ≤ Real.exp K8)
    (h9 : ∀ i ∈ s, |Real.log (J i)| ≤ C9 * M i + η * B i)
    (hneg : -Real.log N ≤ Kn) :
    |Real.log N| ≤ C9 * K8 / c8 + K3 + Kn := by
  obtain ⟨hq, hq1⟩ := r5c_q hp hJ hN hN0
  -- (1) Jensen for `c₈ M` under `ν_a`
  have h1 : ∑ i ∈ s, p i * J i / N * (c8 * M i) ≤ K8 := by
    refine r5c_jensen_le hq hq1 (le_of_eq_of_le ?_ hM)
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  -- (2) Donsker–Varadhan: Jensen for `c'B − log(J/N)` under `ν_a`
  have h2 : ∑ i ∈ s, p i * J i / N * (c' * B i - (Real.log (J i) - Real.log N)) ≤ K3 := by
    refine r5c_jensen_le hq hq1 (le_of_eq_of_le (sum_congr rfl fun i hi => ?_) hB)
    have hJi := hJ i hi
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hJi, Real.exp_log hN0]
    field_simp
  -- (3) `KL ≥ 0`: Jensen for `−log(J/N)`
  have h3 : ∑ i ∈ s, p i * J i / N * (-(Real.log (J i) - Real.log N)) ≤ 0 := by
    have hs : ∑ i ∈ s, p i * J i / N * Real.exp (-(Real.log (J i) - Real.log N)) =
        ∑ i ∈ s, p i := by
      refine sum_congr rfl fun i hi => ?_
      have hJi := hJ i hi
      rw [Real.exp_neg, Real.exp_sub, Real.exp_log hJi, Real.exp_log hN0]
      field_simp
    exact r5c_jensen_le hq hq1 (by rw [hs, hp1, Real.exp_zero])
  -- (4) pointwise `(R9)`
  have h4 : ∑ i ∈ s, p i * J i / N * Real.log (J i) ≤
      C9 * ∑ i ∈ s, p i * J i / N * M i + η * ∑ i ∈ s, p i * J i / N * B i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := (le_abs_self _).trans (h9 i hi)
    nlinarith [hq i hi]
  have hEB0 : 0 ≤ ∑ i ∈ s, p i * J i / N * B i :=
    sum_nonneg fun i hi => mul_nonneg (hq i hi) (hB0 i hi)
  have e1 : ∑ i ∈ s, p i * J i / N * (c8 * M i) = c8 * ∑ i ∈ s, p i * J i / N * M i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, p i * J i / N * (c' * B i - (Real.log (J i) - Real.log N)) =
      c' * ∑ i ∈ s, p i * J i / N * B i -
        (∑ i ∈ s, p i * J i / N * Real.log (J i) - Real.log N) := by
    have h : ∀ i ∈ s, p i * J i / N * (c' * B i - (Real.log (J i) - Real.log N)) =
        c' * (p i * J i / N * B i) - p i * J i / N * Real.log (J i) +
          Real.log N * (p i * J i / N) := fun i _ => by ring
    rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hq1]; ring
  have e3 : ∑ i ∈ s, p i * J i / N * (-(Real.log (J i) - Real.log N)) =
      -(∑ i ∈ s, p i * J i / N * Real.log (J i) - Real.log N) := by
    have h : ∀ i ∈ s, p i * J i / N * (-(Real.log (J i) - Real.log N)) =
        Real.log N * (p i * J i / N) - p i * J i / N * Real.log (J i) := fun i _ => by ring
    rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, hq1]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have hCEM : C9 * ∑ i ∈ s, p i * J i / N * M i ≤ C9 * K8 / c8 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc8).2 (by linarith)) hC9
  have h2η : 2 * η * ∑ i ∈ s, p i * J i / N * B i ≤ c' * ∑ i ∈ s, p i * J i / N * B i :=
    mul_le_mul_of_nonneg_right hη hEB0
  have hC9K : 0 ≤ C9 * K8 / c8 := div_nonneg (mul_nonneg hC9 hK8) hc8.le
  rw [abs_le]
  constructor <;> linarith

/-- **Density moment** (`chain.md:160–164`): `E_ν (J/N)^{1+τ} ≤ 3 e^{2K_N + K₈ + K₃}`. -/
lemma r5c_dens (hp : ∀ i ∈ s, 0 ≤ p i) (hJ : ∀ i ∈ s, 0 < J i)
    (hN : N = ∑ i ∈ s, p i * J i) (hN0 : 0 < N) (hB0 : ∀ i ∈ s, 0 ≤ B i)
    {c' c8 C9 η τ K3 K8 KN : ℝ} (hC9 : 0 ≤ C9) (hη0 : 0 ≤ η) (hη4 : 4 * η ≤ c')
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτC : 2 * τ * C9 ≤ c8) (hK3 : 0 ≤ K3) (hK8 : 0 ≤ K8)
    (hB : ∑ i ∈ s, p i * Real.exp (c' * B i) ≤ Real.exp K3)
    (hM : (∑ i ∈ s, p i * (J i * Real.exp (c8 * M i))) / N ≤ Real.exp K8)
    (h9 : ∀ i ∈ s, |Real.log (J i)| ≤ C9 * M i + η * B i)
    (hKN : |Real.log N| ≤ KN) :
    ∑ i ∈ s, p i * (J i / N) ^ (1 + τ) ≤ 3 * Real.exp (2 * KN + K8 + K3) := by
  have hKN0 : 0 ≤ KN := (abs_nonneg _).trans hKN
  set E := Real.exp (τ * KN)
  set X := ∑ i ∈ s, p i * (J i / N) ^ (1 + τ)
  have hpt : ∀ i ∈ s, p i * (J i / N) ^ (1 + τ) ≤
      E / 2 * (p i * J i / N + p i * (J i * Real.exp (c8 * M i)) / N) +
        p i * (J i / N) ^ (1 + τ) / 2 + E * Real.exp KN / 2 * (p i * Real.exp (c' * B i)) := by
    intro i hi
    have hr : 0 < J i / N := div_pos (hJ i hi) hN0
    have hl : Real.log (J i / N) ≤ C9 * M i + η * B i + KN := by
      rw [Real.log_div (hJ i hi).ne' hN0.ne']
      have a := (le_abs_self _).trans (h9 i hi)
      have b := (neg_le_abs (Real.log N)).trans hKN
      linarith
    have := r5c_dens_pt hr hτ0 hτ1 hC9 hη0 hτC hη4 (hB0 i hi) hl
    have hpi := hp i hi
    calc p i * (J i / N) ^ (1 + τ)
        ≤ p i * (E / 2 * (J i / N + J i / N * Real.exp (c8 * M i)) + (J i / N) ^ (1 + τ) / 2 +
            E * Real.exp KN / 2 * Real.exp (c' * B i)) := mul_le_mul_of_nonneg_left this hpi
      _ = _ := by ring
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum, sum_add_distrib,
    ← sum_div, ← sum_div, ← hN, div_self hN0.ne'] at hsum
  have hE : E ≤ Real.exp KN := Real.exp_le_exp.2 (by nlinarith)
  have hE0 : 0 < E := Real.exp_pos _
  have hX : X ≤ E * (1 + Real.exp K8) + E * Real.exp KN * Real.exp K3 := by
    have a : E / 2 * (1 + (∑ i ∈ s, p i * (J i * Real.exp (c8 * M i))) / N) ≤
        E / 2 * (1 + Real.exp K8) := by gcongr
    have b : E * Real.exp KN / 2 * ∑ i ∈ s, p i * Real.exp (c' * B i) ≤
        E * Real.exp KN / 2 * Real.exp K3 := by gcongr
    linarith
  have hK8' : 1 ≤ Real.exp K8 := Real.one_le_exp hK8
  have f1 : E * (1 + Real.exp K8) ≤ 2 * Real.exp (2 * KN + K8 + K3) := by
    have : Real.exp KN * Real.exp K8 ≤ Real.exp (2 * KN + K8 + K3) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have : E * (1 + Real.exp K8) ≤ Real.exp KN * (2 * Real.exp K8) :=
      mul_le_mul hE (by linarith) (by positivity) (Real.exp_pos _).le
    nlinarith
  have f2 : E * Real.exp KN * Real.exp K3 ≤ Real.exp (2 * KN + K8 + K3) := by
    have : Real.exp KN * Real.exp KN * Real.exp K3 ≤ Real.exp (2 * KN + K8 + K3) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have : E * Real.exp KN * Real.exp K3 ≤ Real.exp KN * Real.exp KN * Real.exp K3 := by gcongr
    linarith
  linarith

end abstract

/-! ## §2. Model bridges -/

section model

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `ν(ω) ≥ 0` (`SCChainDefs.lean:165`). -/
lemma r5c_nuLaw_nonneg {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (D ω : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) :
    0 ≤ nuLaw H X d u D ω := by
  unfold nuLaw SCClock.hcE
  refine div_nonneg (sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hact v) ?_)
    (SCClock.Zw_pos (G := H) hact univ).le
  dsimp only
  split_ifs <;> norm_num

/-- `ν` is a probability on `D.powerset` (`CompT4.nuExp_eq_hcE`, `SCClock.hcE_const`). -/
lemma r5c_nuLaw_sum {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (D : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) :
    ∑ ω ∈ D.powerset, nuLaw H X d u D ω = 1 := by
  have h := CompT4.nuExp_eq_hcE H X d u D (fun _ => 1)
  unfold nuExp at h
  simp only [mul_one] at h
  rw [h, SCClock.hcE_const hact]

/-- `E_ν F_ω(y) = F_{∅,∅}(y)` (`FwCondStmt` at `D` and at `∅`, `SCSparseDefs.lean:517`). -/
lemma r5c_meanF {d : ℕ} (H_fwc : SCSparse.FwCondStmt d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (u : V → ℝ) (Y D : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hpos : ∀ i ∈ Y, 0 < SCArms.extAct d X u i) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1)
    (hFar : SCSparse.FarFromD H D Y) (y : V → ℂ) :
    ∑ ω ∈ D.powerset, ((nuLaw H X d u D ω : ℝ) : ℂ) * SCSparse.Fw H X d u Y D ω y =
      SCSparse.Fw H X d u Y ∅ ∅ y := by
  have hZ := SCClock.Zw_pos (G := H) hact univ
  have hZC : ((SCClock.Zw H (SCArms.extAct d X u) univ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hZ.ne'
  have hFar0 : SCSparse.FarFromD H ∅ Y := fun _ _ z hz => absurd hz (notMem_empty z)
  have h0 := H_fwc V H X u Y ∅ hact hpos hu hFar0 ∅ subset_rfl y
  simp only [inter_empty, if_true] at h0
  have hW0 : (∑ I ∈ indepSets H univ, ∏ v ∈ I, SCArms.extAct d X u v) =
      SCClock.Zw H (SCArms.extAct d X u) univ := rfl
  rw [hW0] at h0
  have hnu : ∀ ω, nuLaw H X d u D ω =
      (∑ I ∈ indepSets H univ, if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) /
        SCClock.Zw H (SCArms.extAct d X u) univ := by
    intro ω
    unfold nuLaw SCClock.hcE
    congr 1
    exact sum_congr rfl fun I _ => by by_cases h : I ∩ D = ω <;> simp [h]
  have key : ∀ ω ∈ D.powerset, ((nuLaw H X d u D ω : ℝ) : ℂ) * SCSparse.Fw H X d u Y D ω y =
      (∑ I ∈ indepSets H univ, (if I ∩ D = ω then
          ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) *
            ∏ i ∈ Y, SCSparse.ellC d (y i) (decide (i ∈ I)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) else 0)) /
        ((SCClock.Zw H (SCArms.extAct d X u) univ : ℝ) : ℂ) := by
    intro ω hω
    rw [H_fwc V H X u Y D hact hpos hu hFar ω (mem_powerset.1 hω) y, hnu ω]
    push_cast
    field_simp
  rw [sum_congr rfl key, ← sum_div, sum_comm]
  have hinner : ∀ I ∈ indepSets H univ, (∑ ω ∈ D.powerset, (if I ∩ D = ω then
          ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) *
            ∏ i ∈ Y, SCSparse.ellC d (y i) (decide (i ∈ I)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) else 0)) =
        ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) *
            ∏ i ∈ Y, SCSparse.ellC d (y i) (decide (i ∈ I)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) := by
    intro I _
    rw [sum_ite_eq]
    simp [inter_subset_right]
  rw [sum_congr rfl hinner, h0]
  field_simp

/-- `E_ν μ_i = μ_i(∅,∅)` for `i ∈ Y` (`F_ω(u) = 1`, `SCSparse.fw_cl_one`). -/
lemma r5c_meanGrad {d : ℕ} (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ) (Y D : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hpos : ∀ i ∈ Y, 0 < SCArms.extAct d X u i)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (hFar : SCSparse.FarFromD H D Y) (i : V) :
    ∑ ω ∈ D.powerset, ((nuLaw H X d u D ω : ℝ) : ℂ) *
        SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) =
      SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u) := by
  have h1 : ∀ ω, SCSparse.Fw H X d u Y D ω (SCSparse.cl u) = 1 :=
    fun ω => SCSparse.fw_cl_one H X d u Y D ω hd hact hu
  have h0 : SCSparse.Fw H X d u Y ∅ ∅ (SCSparse.cl u) = 1 :=
    SCSparse.fw_cl_one H X d u Y ∅ ∅ hd hact hu
  simp only [SCSparse.gradLog, SCSparse.dPart, h1, h0, div_one]
  rw [← r5c_meanF H_fwc H X u Y D hact hpos hu hFar, ← r5c_meanF H_fwc H X u Y D hact hpos hu hFar,
    ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

/-- Restated from `SCInterpN_i9_log.lean:229` (private there). -/
lemma r5c_conj_fNum_cl {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.fNum H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.fNum H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.fNum SCSparse.cl SCSparse.ellC
  simp only [map_sum, map_mul, map_prod, map_div₀, map_add, map_one, Complex.conj_ofReal]

/-- Restated from `SCInterpN_i9_log.lean:237` (private there). -/
lemma r5c_conj_Fw_cl {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.Fw H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.Fw H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.Fw
  rw [map_div₀, r5c_conj_fNum_cl, r5c_conj_fNum_cl]

/-- Restated from `SCInterpN_i9_log.lean:245` (private there): the base score is real. -/
lemma r5c_conj_gradLog_Fw_cl {d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y' D ω : Finset V) (i : V) :
    starRingEnd ℂ (SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)) =
      SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) := by
  have hupd1 : Function.update (SCSparse.cl u) i (1 : ℂ) =
      SCSparse.cl (Function.update u i (1 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  have hupd0 : Function.update (SCSparse.cl u) i (0 : ℂ) =
      SCSparse.cl (Function.update u i (0 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  unfold SCSparse.gradLog SCSparse.dPart
  rw [hupd1, hupd0, map_div₀, map_sub, r5c_conj_Fw_cl, r5c_conj_Fw_cl, r5c_conj_Fw_cl]

/-- `‖μ_i(∅,∅)‖² = (E_ν Re μ_i)²`: links the `(I7)` budget to `(R6)`. -/
lemma r5c_Zsq_eq {d : ℕ} (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ) (Y D : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hpos : ∀ i ∈ Y, 0 < SCArms.extAct d X u i)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (hFar : SCSparse.FarFromD H D Y) (i : V) :
    ‖SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)‖ ^ 2 =
      (nuExp H X d u D (fun ω =>
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re)) ^ 2 := by
  have him := Complex.conj_eq_iff_im.1 (r5c_conj_gradLog_Fw_cl (d := d) H X u Y ∅ ∅ i)
  have hre : nuExp H X d u D (fun ω =>
      (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re) =
      (SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)).re := by
    rw [← r5c_meanGrad hd H_fwc H X u Y D hact hpos hu hFar i, Complex.re_sum]
    unfold nuExp
    exact sum_congr rfl fun ω _ => (Complex.re_ofReal_mul _ _).symm
  have hsq : ‖SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)‖ ^ 2 =
      (SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)).re ^ 2 +
        (SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hre, hsq, him]; ring

/-- Restated from `SCStaticN_transport.lean:168` (that module is not in the build). -/
lemma r5c_indepSets_GS {d : ℕ} (P : DirectedProblem V d) {T : Finset V} (hT : T ⊆ P.S) :
    indepSets P.GS T = indepSets P.G T := by
  ext I
  simp only [indepSets, mem_filter, mem_powerset]
  refine and_congr_right fun hIT => ?_
  constructor
  · intro h x hx y hy hadj
    exact h x hx y hy ⟨hadj, hT (hIT hx), hT (hIT hy)⟩
  · intro h x hx y hy hadj
    exact h x hx y hy hadj.1

/-- `Z_{G_S}(λ_c, extV) = Z_G(λ_c, extV)` (`ScaleLocal.lean:1555`, `PartitionFunction.lean:25`). -/
lemma r5c_Zw_GS {d : ℕ} (P : DirectedProblem V d) (l : List V) :
    SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) =
      CritFPTAS.Z P.G (lamc d) (SCClkRows.extV P l) := by
  unfold SCClock.Zw CritFPTAS.Z
  rw [r5c_indepSets_GS P (by unfold SCClkRows.extV; exact sdiff_subset)]
  exact sum_congr rfl fun I _ => prod_const _

/-- Reciprocal bound (`chain.md:108–109`) from the aux comparison, `Hlab(p₀)`, `U ≥ 2^{-bR_t}`, `c_* ≥ 1`. -/
lemma r5c_recip {N Q U K lf Hn cst Cba CH bS R bexp Φ : ℝ} (hN0 : 0 < N)
    (haux : Real.exp (-(Cba * bS)) / N ≤ Q) (hQ : Q * (cst * U) = K * lf)
    (hH : Real.exp (-(CH * bS)) * (K * lf) ≤ Hn) (hU : ((1 : ℝ) / 2) ^ (bexp * R) ≤ U)
    (hcst : 1 ≤ cst) (hΦ : Hn ≤ Φ) (hHn : 0 ≤ Hn) (hbexp : 0 ≤ bexp) :
    N⁻¹ ≤ Φ * Real.exp ((Cba + CH) * bS + bexp * Real.log 2 * (1 + R)) := by
  have hU0 : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hU
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hUinv : U⁻¹ ≤ Real.exp (bexp * Real.log 2 * R) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv] at hU
    rw [inv_le_comm₀ hU0 (Real.exp_pos _), ← Real.exp_neg]
    refine le_of_eq_of_le ?_ hU
    ring_nf
  have hKl : K * lf ≤ Real.exp (CH * bS) * Hn := by
    have := mul_le_mul_of_nonneg_left hH (Real.exp_pos (CH * bS)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have hQpos : 0 < Q := lt_of_lt_of_le (div_pos (Real.exp_pos _) hN0) haux
  have hQU : Q * U ≤ Real.exp (CH * bS) * Hn := by
    have : Q * U * 1 ≤ Q * U * cst := mul_le_mul_of_nonneg_left hcst (mul_pos hQpos hU0).le
    nlinarith
  have hQ' : Q ≤ Real.exp (CH * bS) * Hn * U⁻¹ := by
    rw [le_mul_inv_iff₀ hU0]; exact hQU
  have hNinv : N⁻¹ ≤ Real.exp (Cba * bS) * Q := by
    have := mul_le_mul_of_nonneg_left haux (Real.exp_pos (Cba * bS)).le
    rwa [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div] at this
  have hΦ0 : 0 ≤ Φ := hHn.trans hΦ
  calc N⁻¹ ≤ Real.exp (Cba * bS) * (Real.exp (CH * bS) * Hn * U⁻¹) :=
        hNinv.trans (mul_le_mul_of_nonneg_left hQ' (Real.exp_pos _).le)
    _ ≤ Real.exp (Cba * bS) * (Real.exp (CH * bS) * Φ * Real.exp (bexp * Real.log 2 * R)) := by
        gcongr
    _ = Φ * Real.exp ((Cba + CH) * bS + bexp * Real.log 2 * R) := by
        rw [Real.exp_add, add_mul, Real.exp_add]; ring
    _ ≤ Φ * Real.exp ((Cba + CH) * bS + bexp * Real.log 2 * (1 + R)) := by
        gcongr
        nlinarith [mul_nonneg hbexp hl2]

/-- `1 + log Φ` is a charge when `E Φ^{16} ≤ (2n+2)^{C_Φ}` and `Φ ≥ 1`. -/
lemma r5c_charge_log {d t n : ℕ} {CΦ : ℝ} {Φ : Word d t → ℝ} (hΦ1 : ∀ w, 1 ≤ Φ w)
    (h16 : ∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ CΦ) :
    SCForest.IsCharge d t n 1 (CΦ + 2) (fun w => 1 + Real.log (Φ w)) := by
  have hb : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  refine ⟨fun w => by linarith [Real.log_nonneg (hΦ1 w)], ?_⟩
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  have hpt : ∀ w : Word d t, mass d t * Real.exp (1 * (1 + Real.log (Φ w))) ≤
      3 * (mass d t * Φ w ^ 16) := by
    intro w
    have hΦ0 : 0 < Φ w := lt_of_lt_of_le one_pos (hΦ1 w)
    rw [one_mul, Real.exp_add, Real.exp_log hΦ0]
    have he : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hp : Φ w ≤ Φ w ^ 16 := le_self_pow₀ (hΦ1 w) (by norm_num)
    have : Real.exp 1 * Φ w ≤ 3 * Φ w ^ 16 := mul_le_mul he hp hΦ0.le (by norm_num)
    nlinarith
  calc ∑ w : Word d t, mass d t * Real.exp (1 * (1 + Real.log (Φ w)))
      ≤ ∑ w : Word d t, 3 * (mass d t * Φ w ^ 16) := sum_le_sum fun w _ => hpt w
    _ = 3 * ∑ w : Word d t, mass d t * Φ w ^ 16 := by rw [mul_sum]
    _ ≤ (2 * (n : ℝ) + 2) ^ (2 : ℝ) * (2 * (n : ℝ) + 2) ^ CΦ := by
        rw [Real.rpow_two]
        gcongr
        nlinarith
    _ = (2 * (n : ℝ) + 2) ^ (CΦ + 2) := by
        rw [Real.rpow_add (by linarith), mul_comm]

/-- `1 + R_t` is a charge (`DirectedProblem.sdl_expmom`, rate `1/(2M)`). -/
lemma r5c_charge_damp {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) {Dp : V → ℝ} {n : ℕ}
    (hn : P.S.card ≤ n) (hs : P.DampSandwich Dp n) (rb : ℕ) {Ccyc : ℝ}
    (hcyc : UnifRem P.bareLiveP P.bareCycleCharge Ccyc) (hC0 : 0 ≤ Ccyc) (t : ℕ) :
    SCForest.IsCharge d t n (1 / (2 * (Ccyc + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1)))) 3
      (fun w => 1 + P.dampCharge Dp rb t w) := by
  set M : ℝ := Ccyc + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) := by positivity
    linarith
  have hM0 : 0 < M := by linarith
  have h := P.sdl_expmom hd hcyc hn hs rb (M := M) le_rfl hM0 t
  unfold nomE at h
  refine ⟨fun w => by linarith [CompT4.dampCharge_nonneg P hs rb t w], ?_⟩
  have hθ1 : 1 / (2 * M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hb : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hsplit : ∑ w : Word d t, mass d t * Real.exp (1 / (2 * M) * (1 + P.dampCharge Dp rb t w)) =
      Real.exp (1 / (2 * M)) *
        ∑ w : Word d t, mass d t * Real.exp (1 / (2 * M) * P.dampCharge Dp rb t w) := by
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by rw [mul_add, mul_one, Real.exp_add]; ring
  rw [hsplit]
  have he : Real.exp (1 / (2 * M)) ≤ 3 :=
    (Real.exp_le_exp.2 hθ1).trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
  have h8 : (8 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 3
    norm_num at this ⊢
    linarith
  have hS0 : 0 ≤ ∑ w : Word d t, mass d t * Real.exp (1 / (2 * M) * P.dampCharge Dp rb t w) :=
    sum_nonneg fun w _ => mul_nonneg (by unfold mass; positivity) (Real.exp_pos _).le
  nlinarith [Real.exp_pos (1 / (2 * M))]

/-- The `Φ¹⁶` moment from a pointwise comparison with the `(I4)` neutral sum. -/
lemma r5c_phi16 {d t n : ℕ} (hd : 2 ≤ d) {C : ℝ} {Φ g : Word d t → ℝ}
    (hpt : ∀ w, mass d t * Φ w ^ 16 ≤ mass d t + g w)
    (hI : ∑ w : Word d t, g w ≤ (2 * (n : ℝ) + 2) ^ C) :
    ∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ (max C 0 + 1) := by
  have hb : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h1 := sum_le_sum fun w (_ : w ∈ (univ : Finset (Word d t))) => hpt w
  rw [sum_add_distrib, CritTree.sum_mass hd t] at h1
  have a1 : (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ (max C 0) :=
    Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _)
  have a2 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (max C 0) := Real.one_le_rpow hb (le_max_right _ _)
  rw [Real.rpow_add_one (by linarith)]
  nlinarith

/-- `max(1, x)^{16} ≤ 1 + x^{16}` (real power). -/
lemma r5c_max_pow (x : ℝ) : max 1 x ^ 16 ≤ 1 + x ^ (16 : ℝ) := by
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases le_total x 1 with h | h
  · rw [max_eq_left h]; norm_num; positivity
  · rw [max_eq_right h]; linarith

/-- The scalar identity `Q · (c_* U) = K · F(u)` behind `chain.md:108` (`Kext`, `Ze`). -/
lemma r5c_Qid {qinv Zw ZG ZS lf cst U : ℝ} {t : ℕ} (hZw : Zw = ZG) (hZS : ZS ≠ 0)
    (hcs : cst ≠ 0) :
    qinv ^ t * (Zw * lf) / (cst * ZS) * (cst * U) = U * qinv ^ t * (ZG / ZS) * lf := by
  subst hZw
  field_simp

end model

/-! ## §3. Assembly -/

variable {d : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Node 20 `r5_close`** (`chain.md:154–166`; frozen statement `SCChainNodes.lean:117`). -/
theorem r5_close_proof (hd : 2 ≤ d) (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_mu : MuSmallStmt d) (H_aux : AuxGraphIdStmt d) (H_r6 : R6MeanScoreStmt d)
    (H_r8 : R8ActiveMStmt d) (H_r9 : R9PointwiseStmt d) (H_core : SCSparse.SparseCoreStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_P3 : SCInterp.P3Stmt d) (H_I4N : I4NeutralStmt d) :
    R5CloseStmt d := by
  classical
  intro a ha
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0pos : 0 < p0 d := by unfold p0; positivity
  have hp0half : p0 d ≤ 1 / 2 := by
    unfold p0; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha' : 0 < min a (1 - p0 d) := lt_min ha (by linarith)
  have hcst : 1 ≤ cstar d := by
    have hd2 : (0 : ℝ) ≤ ((d : ℝ) ^ 2)⁻¹ := by positivity
    have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
    have hd3 : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 :=
      (inv_anti₀ (by norm_num) h4).trans (by norm_num)
    unfold cstar
    rw [one_le_inv₀ (by linarith)]
    linarith
  have ha₁ : 1 / 2 ≤ 1 - min a (1 / 2) := by have := min_le_right a (1 / 2); linarith
  obtain ⟨Lc, hLc⟩ := H_core (min a (1 - p0 d)) ha'
  obtain ⟨L7, hL7⟩ := SCInterp.N.i7_glue_proof hd H_core H_P3 (min a (1 - p0 d)) ha'
  obtain ⟨L8, hL8⟩ := H_r8 a ha
  refine ⟨max Lc (max L7 L8), fun L hL => ?_⟩
  obtain ⟨τc, cc, C1c, c'c, C3c, Cc, C4c, κc, hτc, hcc, hc'c, hC3c, hCc, hC4c, hκc, Hc⟩ :=
    hLc L (le_trans (le_max_left _ _) hL)
  obtain ⟨τ7, c7, C17, c'7, C37, C7, -, hc7, hc'7, hC37, -, H7⟩ :=
    hL7 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  obtain ⟨c8, C8, cZ8, CZ8, hc8, hC8, hcZ8, H8⟩ :=
    hL8 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  obtain ⟨cZ6, CZ6, C6, hcZ6, hC6, H6⟩ := H_r6 a ha
  obtain ⟨Cba, hCba, Haux1⟩ := H_aux a ha
  obtain ⟨CH, hCH, Haux⟩ := Haux1 (min a (1 / 2)) (lt_min ha (by norm_num)) (min_le_left _ _)
  obtain ⟨Cμ, hCμ, Hmu⟩ := H_mu
  obtain ⟨C9, m₀9, η₉, hC9, hη₉0, hη₉s, H9⟩ := H_r9 Cc κc Cμ hCc hκc hCμ
  obtain ⟨m₁, hm₁⟩ := hη₉s (c'c / 4) (by positivity)
  obtain ⟨rb₀, Hrb⟩ := H_I4N 16 (by norm_num)
  obtain ⟨bexp₀, Hbexp⟩ := Hrb rb₀ le_rfl
  obtain ⟨CI4, HI4⟩ := Hbexp bexp₀ le_rfl
  obtain ⟨Ccyc, hcyc⟩ := bareCycle_unif_proof hd
  -- constants (all fixed before the problem)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMd : 0 < 2 * (max Ccyc 0 + 1 + ((rb₀ + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb₀ + 1)) := by
    positivity
  have hθ : 0 < 1 / (2 * (max Ccyc 0 + 1 + ((rb₀ + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb₀ + 1))) :=
    one_div_pos.2 hMd
  set τ₀ : ℝ := min 1 (c8 / (2 * C9 + 2)) with hτ₀def
  have hτ₀0 : 0 < τ₀ := lt_min one_pos (div_pos hc8 (by linarith))
  have hτ₀1 : τ₀ ≤ 1 := min_le_left _ _
  have hτ₀C : 2 * τ₀ * C9 ≤ c8 := by
    have h := min_le_right 1 (c8 / (2 * C9 + 2))
    rw [← hτ₀def, le_div_iff₀ (by linarith)] at h
    nlinarith
  set cN : ℝ := min (c'c / 2) (c'7 / 2) with hcNdef
  have hcN : 0 < cN := lt_min (by linarith) (by linarith)
  have hcN1 : 2 * cN ≤ c'c := by have := min_le_left (c'c / 2) (c'7 / 2); linarith
  have hcN2 : 2 * cN ≤ c'7 := by have := min_le_right (c'c / 2) (c'7 / 2); linarith
  set cA : ℝ := cN * τ₀ / (1 + τ₀) with hcAdef
  have hcA : 0 < cA := by rw [hcAdef]; positivity
  have hcAN : cA * (1 + τ₀) / τ₀ ≤ cN := le_of_eq (by rw [hcAdef]; field_simp)
  have hcAN' : cA ≤ cN := by
    rw [hcAdef, div_le_iff₀ (by linarith)]; nlinarith
  set Cb : ℝ := Cba + CH with hCbdef
  have hCb : 0 ≤ Cb := by linarith
  set CR0 : ℝ := (bexp₀ : ℝ) * Real.log 2 with hCR0def
  have hCR0 : 0 ≤ CR0 := mul_nonneg (Nat.cast_nonneg _) hl2
  set CN0 : ℝ := C9 * C8 / c8 + C3c + (1 + Cb + CR0) with hCN0def
  have hCN0 : 0 ≤ CN0 := by
    rw [hCN0def]; have := div_nonneg (mul_nonneg hC9 hC8) hc8.le; linarith
  set C7' : ℝ := C37 * (2 + C6 * (1 + CN0)) with hC7'def
  have hC7' : 0 ≤ C7' := by rw [hC7'def]; positivity
  set CA : ℝ := 3 + 2 * CN0 + C8 + 3 * C3c + 2 * C7' with hCAdef
  have hCA : 0 ≤ CA := by rw [hCAdef]; positivity
  set Cmom : ℝ := 2 + 2 * CN0 + C8 + C3c with hCmomdef
  have hCmom : 0 ≤ Cmom := by rw [hCmomdef]; positivity
  have hc1 : 0 < min cc c7 / 2 := div_pos (lt_min hcc hc7) two_pos
  have hc2 : 0 < min (min cc c7 / 2) cZ6 / 2 := div_pos (lt_min hc1 hcZ6) two_pos
  have hc3 : 0 < min (min (min cc c7 / 2) cZ6 / 2) cZ8 / 2 := div_pos (lt_min hc2 hcZ8) two_pos
  have hc4 : 0 < min (min (min (min cc c7 / 2) cZ6 / 2) cZ8 / 2) 1 / 2 :=
    div_pos (lt_min hc3 one_pos) two_pos
  have hc5 := div_pos (lt_min hc4 hθ) two_pos
  refine ⟨τc, Cc, C4c, κc, _, max (max (max (max (max C1c C17) CZ6) CZ8) ((max CI4 0 + 1) + 2)) 3,
    max CI4 0 + 1, cA, CA, Cb, CR0, τ₀, Cmom, rb₀, max m₀9 m₁,
    hτc, hCc, hC4c, hκc, hc5, hcA, hCA, hCb, hCR0, hτ₀0, hCmom, ?_⟩
  intro V _ _ P Dp n hSn hVn hDp t
  obtain ⟨Zcore, hZcore, HZcore⟩ := Hc V P n hSn t
  obtain ⟨Z7, hZ7, HZ7⟩ := H7 V P n hSn t
  obtain ⟨Z6, hZ6, HZ6⟩ := H6 V P Dp n hSn hDp t
  obtain ⟨Z8, hZ8, HZ8⟩ := H8 V P n hSn hVn t
  have HI := HI4 V P Dp n hSn hDp t
  have hDp01 : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := fun v => P.sdl_sandwich_bounds hDp v
  set Φ : Word d t → ℝ := fun w => if P.live w then
    max 1 ‖SCInterp.Hlab P Dp rb₀ bexp₀ w (fun _ _ => (p0 d : ℂ))‖ else 1 with hΦdef
  have hΦ1 : ∀ w, 1 ≤ Φ w := by
    intro w; rw [hΦdef]; dsimp only; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hΦ16 : ∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ (max CI4 0 + 1) := by
    refine r5c_phi16 hd (fun w => ?_) HI
    rw [hΦdef]; dsimp only
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left
        (r5c_max_pow ‖SCInterp.Hlab P Dp rb₀ bexp₀ w (fun _ _ => (p0 d : ℂ))‖) hm
      linarith
    · simp
  have hZΦ := r5c_charge_log hΦ1 hΦ16
  have hcyc' : UnifRem P.bareLiveP P.bareCycleCharge (max Ccyc 0) :=
    fun k t w => le_trans (hcyc V P k t w) (le_max_left _ _)
  have hZd := r5c_charge_damp hd P hSn hDp rb₀ hcyc' (le_max_right _ _) t
  have hZc := SCForest.isCharge_add hc4 hθ
    (SCForest.isCharge_add hc3 one_pos
      (SCForest.isCharge_add hc2 hcZ8
        (SCForest.isCharge_add hc1 hcZ6
          (SCForest.isCharge_add hcc hc7 hZcore hZ7) hZ6) hZ8) hZΦ) hZd
  refine ⟨Φ, fun w => Zcore w + Z7 w + Z6 w + Z8 w + (1 + Real.log (Φ w)) +
      (1 + P.dampCharge Dp rb₀ t w), hΦ1, hΦ16, hZc, ?_⟩
  intro w hw par hpar m hm l H X D Y bS Z0 u hu
  have hbl : P.bareLiveP t w := P.sdl_bareLive_of_live w hw
  have hm9 : m₀9 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
  have hη4 : 4 * η₉ m ≤ c'c := by have := hm₁ m hm1; linarith
  have hη2 : 2 * η₉ m ≤ c'c := by linarith [hη₉0 m]
  obtain ⟨hYO, hYX, hCF, hFar, hlab⟩ := H_ret V P w par m L a u
  obtain ⟨hLab, hact⟩ := hlab ha hu
  have hu1 : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := fun i hi => by
    rw [hu.1 i hi]; exact ⟨hp0pos.le, by linarith⟩
  have hpos : ∀ i ∈ Y, 0 < SCArms.extAct d X u i := by
    intro i hi
    have hiX : i ∈ X := hYX hi
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have h1p : 0 < 1 - p0 d := by linarith
    have hden : 0 < 1 + p0 d / ((d : ℝ) - 1) := by
      have := div_nonneg hp0pos.le hd1.le; linarith
    unfold SCArms.extAct SCArms.rootAct
    rw [if_pos hiX, hu.1 i hi]
    exact div_pos (mul_pos (lamc_pos hd) h1p) hden
  -- (S3)/CoreAt/(S6) from SPARSE-CORE and the score budget from (I7)
  have hc := HZcore w t le_rfl
  rw [SCInterp.wpre_self] at hc
  obtain ⟨B, hBlb, hBmom, hBω⟩ := hc hbl par hpar Y Y subset_rfl hYX hFar u hLab
  have h7 := HZ7 w t le_rfl
  rw [SCInterp.wpre_self] at h7
  obtain ⟨B7, hB7lb, hB7mom, -⟩ := h7 hbl par hpar Y hYX hFar u hLab
  refine ⟨B, ?_⟩
  intro N A
  obtain ⟨-, -, -, -, hasg, hown, hmult, -, -, -⟩ := H_own V P w hbl
  have hkt : ∀ i ∈ Y, ownerIdxNat P w i < t := fun i hi => by
    obtain ⟨hk, -⟩ := hown i (hYO hi); exact hk
  have hmultY : ∀ k : ℕ, (Y.filter (fun i => ownerIdxNat P w i = k)).card ≤ d := fun k =>
    (card_le_card (filter_subset_filter _ hYO)).trans ((hmult k).trans (Nat.sub_le d 1))
  have hmu := Hmu V P w hbl par L m hpar u hu.1
    (fun i hi => ⟨(hu.2 i hi).1, by linarith [(hu.2 i hi).2]⟩)
  obtain ⟨hN0, hJ, -, haux_lo, haux_up, hHlab⟩ := Haux V P w hbl par L m hpar u hu
  have h6 := HZ6 w hw par L m hpar u hu
  have h8 := HZ8 w hw par m hpar u hu
  -- bookkeeping for `Z₀`
  have hZcore1 := hZcore.1 w
  have hZ71 := hZ7.1 w
  have hZ61 := hZ6.1 w
  have hZ81 := hZ8.1 w
  have hlogΦ : 0 ≤ Real.log (Φ w) := Real.log_nonneg (hΦ1 w)
  have hR0 : 0 ≤ P.dampCharge Dp rb₀ t w := CompT4.dampCharge_nonneg P hDp rb₀ t w
  have hbias : 0 ≤ biasCharge P t w := CompT4.biasCharge_nonneg P w
  have hbSdef : bS = bStar P w par m := rfl
  have hbS2 : 2 ≤ bS := by
    rw [hbSdef]; unfold bStar
    have h1 : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hcard : ((X \ Y).card : ℝ) ≤ bS := CompT4.card_sdiff_le_bStar P w par m
  have hcard0 : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
  have hZ0 : Z0 = Zcore w + Z7 w + Z6 w + Z8 w + (1 + Real.log (Φ w)) +
      (1 + P.dampCharge Dp rb₀ t w) + bS + biasCharge P t w := rfl
  have hZ01 : 1 ≤ Z0 := by rw [hZ0]; linarith
  have hBlb' : ∀ ω, Zcore w + ((X \ Y).card : ℝ) ≤ B ω := hBlb
  have hB1 : ∀ ω, 1 ≤ B ω := fun ω => by linarith [hBlb' ω]
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => by linarith [hB1 ω]
  have hB7lb' : ∀ ω, Z7 w + ((X \ Y).card : ℝ) +
      ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 ≤ B7 ω :=
    hB7lb
  have hB70 : ∀ ω, 0 ≤ B7 ω := fun ω => by
    have := hB7lb' ω
    have : 0 ≤ ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω => add_nonneg (hB0 ω) (sum_nonneg fun _ _ => sq_nonneg _)
  -- the probability `ν`
  have hp : ∀ ω ∈ D.powerset, 0 ≤ nuLaw H X d u D ω := fun ω _ => r5c_nuLaw_nonneg H X u D ω hact
  have hp1 : ∑ ω ∈ D.powerset, nuLaw H X d u D ω = 1 := r5c_nuLaw_sum H X u D hact
  have hJ' : ∀ ω ∈ D.powerset, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω := fun ω _ => hJ ω
  -- (S3) and (R8) inputs
  have hK3 : 0 ≤ C3c * Z0 := mul_nonneg hC3c (by linarith)
  have hK8 : 0 ≤ C8 * Z0 := mul_nonneg hC8 (by linarith)
  have hKn : 0 ≤ (1 + Cb + CR0) * Z0 := mul_nonneg (by linarith) (by linarith)
  have hB3 : ∑ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (c'c * B ω) ≤
      Real.exp (C3c * Z0) := by
    have e := CompT4.nuExp_eq_hcE H X d u D (fun ω => Real.exp (c'c * B ω))
    refine (le_of_eq_of_le e hBmom).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC3c))
    show Zcore w + ((X \ Y).card : ℝ) ≤ Z0
    rw [hZ0]; linarith
  have hM8 : (∑ ω ∈ D.powerset, nuLaw H X d u D ω *
      (Jval H X d u Y D (ownerIdxNat P w) t ω *
        Real.exp (c8 * Mbar H X d u Y D (ownerIdxNat P w) t ω))) / N ≤ Real.exp (C8 * Z0) := by
    refine (r5c_le_exp_of_log_le h8).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC8))
    show Z8 w + bS + biasCharge P t w ≤ Z0
    rw [hZ0]; linarith
  have h9' : ∀ ω ∈ D.powerset, |Real.log (Jval H X d u Y D (ownerIdxNat P w) t ω)| ≤
      C9 * Mbar H X d u Y D (ownerIdxNat P w) t ω + η₉ m * B ω := by
    intro ω _
    have h := H9 V H X par u Y D ω (ownerIdxNat P w) t τc (B ω) m hm9 hYX hkt hmultY hCF hFar
      hu.1 hact hτc (hB0 ω) (hBω ω).1 (hmu ω)
    have : 0 ≤ ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- reciprocal bound (`chain.md:108–109`)
  have hHl := (hHlab Dp rb₀ bexp₀ hDp01 (fun _ _ => p0 d) u
      (fun _ _ => ⟨hp0pos.le, by linarith⟩)
      (fun i hi => by rw [hu.1 i hi]; exact ⟨hp0pos.le, by linarith⟩)
      (fun _ _ => rfl) (fun k s _ i hi _ => (hu.1 i hi).symm)).1
  have hUb := (P.dampU_bounds Dp hDp01 rb₀ bexp₀ w hw).1
  have hZS : 0 < CritFPTAS.Z P.G (lamc d) P.S := CritFPTAS.Z_pos (lamc_pos hd).le P.S
  have hcs0 : 0 < cstar d := by linarith
  have hQid : (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) *
      (cstar d * P.dampU Dp rb₀ bexp₀ t w) =
      SCInterp.Kext P Dp rb₀ bexp₀ w * SCScores.labF P l u := by
    unfold SCInterp.Kext Ze
    exact r5c_Qid (r5c_Zw_GS P l) hZS.ne' hcs0.ne'
  have hΦHl : ‖SCInterp.Hlab P Dp rb₀ bexp₀ w (fun _ _ => (p0 d : ℂ))‖ ≤ Φ w := by
    rw [hΦdef]; dsimp only; rw [if_pos hw]; exact le_max_right _ _
  have hrec : N⁻¹ ≤ Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) :=
    r5c_recip hN0 haux_lo hQid hHl hUb hcst hΦHl (norm_nonneg _) (Nat.cast_nonneg _)
  have hneg : -Real.log N ≤ (1 + Cb + CR0) * Z0 := by
    have hΦ0 : 0 < Φ w := lt_of_lt_of_le one_pos (hΦ1 w)
    have e : Real.log (Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w))) =
        Real.log (Φ w) + (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) := by
      rw [Real.log_mul hΦ0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1 : -Real.log N ≤
        Real.log (Φ w) + (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) := by
      rw [← e, ← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 hN0) hrec
    have h2 : Cb * bS ≤ Cb * Z0 := mul_le_mul_of_nonneg_left (by rw [hZ0]; linarith) hCb
    have h3 : CR0 * (1 + P.dampCharge Dp rb₀ t w) ≤ CR0 * Z0 :=
      mul_le_mul_of_nonneg_left (by rw [hZ0]; linarith) hCR0
    have h4 : Real.log (Φ w) ≤ Z0 := by rw [hZ0]; linarith
    linarith
  -- normalization (`chain.md:156–158`)
  have hlogN : |Real.log N| ≤ CN0 * Z0 := by
    have h := r5c_logN (s := D.powerset) (p := fun ω => nuLaw H X d u D ω)
      (J := fun ω => Jval H X d u Y D (ownerIdxNat P w) t ω) (B := B)
      (M := fun ω => Mbar H X d u Y D (ownerIdxNat P w) t ω) (N := N)
      hp hp1 hJ' rfl hN0 (fun ω _ => hB0 ω) hc8 hC9 hη2 hK3 hK8 hKn hB3 hM8 h9' hneg
    refine h.trans (le_of_eq ?_)
    rw [hCN0def]; ring
  have hKN : 0 ≤ CN0 * Z0 := (abs_nonneg _).trans hlogN
  -- `(R6)` and the `(I7)` budget
  have hZsq : ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)‖ ^ 2 ≤
      C6 * (1 + CN0) * Z0 := by
    rw [sum_congr rfl fun i _ => r5c_Zsq_eq hd H_fwc H X u Y D hact hpos hu1 hFar i]
    refine h6.trans ?_
    have hmx : max 0 (Real.log N) ≤ CN0 * Z0 := max_le hKN ((le_abs_self _).trans hlogN)
    have hZ6le : Z6 w + bS ≤ Z0 := by rw [hZ0]; linarith
    show C6 * (Z6 w + bS + max 0 (Real.log N)) ≤ C6 * (1 + CN0) * Z0
    have := mul_le_mul_of_nonneg_left (add_le_add hZ6le hmx) hC6
    linarith
  have hB7' : ∑ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (c'7 * B7 ω) ≤
      Real.exp (C7' * Z0) := by
    have e := CompT4.nuExp_eq_hcE H X d u D (fun ω => Real.exp (c'7 * B7 ω))
    refine (le_of_eq_of_le e hB7mom).trans (Real.exp_le_exp.2 ?_)
    show C37 * (Z7 w + ((X \ Y).card : ℝ) +
      ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)‖ ^ 2) ≤ C7' * Z0
    have hZ7le : Z7 w + ((X \ Y).card : ℝ) ≤ 2 * Z0 := by rw [hZ0]; linarith
    have hle : Z7 w + ((X \ Y).card : ℝ) +
        ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y ∅ ∅) i (SCSparse.cl u)‖ ^ 2 ≤
        (2 + C6 * (1 + CN0)) * Z0 := by linarith
    have := mul_le_mul_of_nonneg_left hle hC37
    rw [hC7'def]; linarith
  -- neutral exponential moment of `A`
  have hneut : ∑ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (cN * A ω) ≤
      Real.exp (C3c * Z0 + C7' * Z0) := by
    have hpt : ∀ ω ∈ D.powerset, nuLaw H X d u D ω * Real.exp (cN * A ω) ≤
        (nuLaw H X d u D ω * Real.exp (c'c * B ω) + nuLaw H X d u D ω * Real.exp (c'7 * B7 ω)) /
          2 := by
      intro ω hω
      have hAB : A ω ≤ B ω + B7 ω := by
        show B ω + ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 ≤
          B ω + B7 ω
        linarith [hB7lb' ω]
      have h1 : Real.exp (cN * A ω) ≤ Real.exp (cN * B ω + cN * B7 ω) := by
        have := mul_le_mul_of_nonneg_left hAB hcN.le
        exact Real.exp_le_exp.2 (by linarith only [this])
      have h2 := r5c_exp_add_le (cN * B ω) (cN * B7 ω)
      have h3 : Real.exp (2 * (cN * B ω)) ≤ Real.exp (c'c * B ω) := by
        have := mul_le_mul_of_nonneg_right hcN1 (hB0 ω)
        exact Real.exp_le_exp.2 (by linarith only [this])
      have h4 : Real.exp (2 * (cN * B7 ω)) ≤ Real.exp (c'7 * B7 ω) := by
        have := mul_le_mul_of_nonneg_right hcN2 (hB70 ω)
        exact Real.exp_le_exp.2 (by linarith only [this])
      have h5 : Real.exp (cN * A ω) ≤ (Real.exp (c'c * B ω) + Real.exp (c'7 * B7 ω)) / 2 := by
        linarith only [h1, h2, h3, h4]
      have := mul_le_mul_of_nonneg_left h5 (hp ω hω)
      linarith only [this]
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_div, sum_add_distrib]
    have hK7 : 0 ≤ C7' * Z0 := mul_nonneg hC7' (by linarith only [hZ01])
    have e1 : Real.exp (C3c * Z0) ≤ Real.exp (C3c * Z0 + C7' * Z0) :=
      Real.exp_le_exp.2 (by linarith only [hK7])
    have e2 : Real.exp (C7' * Z0) ≤ Real.exp (C3c * Z0 + C7' * Z0) :=
      Real.exp_le_exp.2 (by linarith only [hK3])
    linarith only [e1, e2, hB3, hB7']
  -- density moment (`chain.md:160–164`)
  have hdens := r5c_dens (s := D.powerset) (p := fun ω => nuLaw H X d u D ω)
    (J := fun ω => Jval H X d u Y D (ownerIdxNat P w) t ω) (B := B)
    (M := fun ω => Mbar H X d u Y D (ownerIdxNat P w) t ω) (N := N)
    hp hJ' rfl hN0 (fun ω _ => hB0 ω) hC9 (hη₉0 m) hη4 hτ₀0 hτ₀1 hτ₀C hK3 hK8 hB3 hM8 h9' hlogN
  -- active exponential moment of `A` (transfer)
  have hactive : nuActExp H X d u Y D (ownerIdxNat P w) t (fun ω => Real.exp (cA * A ω)) ≤
      3 * Real.exp (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + Real.exp (C3c * Z0 + C7' * Z0) := by
    show (∑ ω ∈ D.powerset, nuLaw H X d u D ω *
      (Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * A ω))) / N ≤ _
    rw [sum_div]
    have hpt : ∀ ω ∈ D.powerset, nuLaw H X d u D ω *
        (Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * A ω)) / N ≤
        nuLaw H X d u D ω * (Jval H X d u Y D (ownerIdxNat P w) t ω / N) ^ (1 + τ₀) +
          nuLaw H X d u D ω * Real.exp (cN * A ω) := by
      intro ω hω
      have hr : 0 < Jval H X d u Y D (ownerIdxNat P w) t ω / N := div_pos (hJ ω) hN0
      have h := mul_le_mul_of_nonneg_left (r5c_act_pt hr hτ₀0 (hA0 ω) hcAN) (hp ω hω)
      have e : nuLaw H X d u D ω *
          (Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * A ω)) / N =
          nuLaw H X d u D ω *
            (Jval H X d u Y D (ownerIdxNat P w) t ω / N * Real.exp (cA * A ω)) := by ring
      rw [e]; linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib]
    linarith
  have hneutA : nuExp H X d u D (fun ω => Real.exp (cA * A ω)) ≤
      Real.exp (C3c * Z0 + C7' * Z0) :=
    le_trans (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcAN' (hA0 ω))) (hp ω hω)) hneut
  have hposν : 0 < nuExp H X d u D (fun ω => Real.exp (cA * A ω)) :=
    lt_of_lt_of_le (Real.exp_pos _) (r5c_jensen (g := fun ω => cA * A ω) hp hp1)
  have hposa : 0 < nuActExp H X d u Y D (ownerIdxNat P w) t (fun ω => Real.exp (cA * A ω)) := by
    obtain ⟨hq, hq1⟩ := r5c_q (N := N) hp hJ' rfl hN0
    have hj := r5c_jensen (g := fun ω => cA * A ω) hq hq1
    show 0 < (∑ ω ∈ D.powerset, nuLaw H X d u D ω *
      (Jval H X d u Y D (ownerIdxNat P w) t ω * Real.exp (cA * A ω))) / N
    rw [sum_div]
    refine lt_of_lt_of_le (Real.exp_pos _) (hj.trans (le_of_eq (sum_congr rfl fun ω _ => ?_)))
    ring
  -- final fields
  refine ⟨hB1, fun ω => (hBω ω).1, fun ω => ?_, fun ω q hq0 hq1 =>
    (hBω ω).2.2.2 (ownerAsg P w) hasg q hq0 hq1, hN0, hJ, ?_, ?_, ?_, hrec, ?_⟩
  · have := (hBω ω).2.2.1 0
    simpa using this
  · refine hlogN.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [hCAdef]; linarith
  · have hl1 := (Real.log_le_iff_le_exp hposν).2 hneutA
    have hact2 : nuActExp H X d u Y D (ownerIdxNat P w) t (fun ω => Real.exp (cA * A ω)) ≤
        Real.exp (3 + (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0)) := by
      refine hactive.trans ?_
      have hK7 : 0 ≤ C7' * Z0 := mul_nonneg hC7' (by linarith)
      have f1 : Real.exp (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) ≤
          Real.exp ((2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0)) :=
        Real.exp_le_exp.2 (by linarith)
      have f2 : Real.exp (C3c * Z0 + C7' * Z0) ≤
          Real.exp ((2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0)) :=
        Real.exp_le_exp.2 (by linarith)
      have f3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have e3 : Real.exp (3 + (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0)) =
          Real.exp 3 *
            Real.exp ((2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e3]
      have f4 := mul_le_mul_of_nonneg_right f3
        (Real.exp_pos ((2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) + (C3c * Z0 + C7' * Z0))).le
      linarith only [f1, f2, f4]
    have hl2' := (Real.log_le_iff_le_exp hposa).2 hact2
    rw [hCAdef]
    linarith only [hl1, hl2', hZ01]
  · refine (hdens.trans ?_)
    have f3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : 3 * Real.exp (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0) ≤
        Real.exp (2 + (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0)) := by
      rw [Real.exp_add 2 (2 * (CN0 * Z0) + C8 * Z0 + C3c * Z0)]
      exact mul_le_mul_of_nonneg_right f3 (Real.exp_pos _).le
    refine this.trans (Real.exp_le_exp.2 ?_)
    rw [hCmomdef]; linarith only [hZ01]
  · refine haux_up.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hN0.le)
    show Cba * bS ≤ Cb * bS
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end N
end SCChain
end CritFPTAS
