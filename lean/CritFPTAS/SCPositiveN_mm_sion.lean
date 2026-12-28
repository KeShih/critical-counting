import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCTransportN_res
import Mathlib.Topology.Sion

/-!
# SC-POSITIVE node [MM-SION] `mm_sion`: proof (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13.3, §14.1, §14.2 (MM-SION), §16.
Frozen statement: `PosMMSionStmt` (`SCPositiveSplit.lean:202`, frozen sha256
`0c0e53a501749a5158ececc020844b13bf370f7c04e3129c68fe2521e944eeee`). No `may_assume`.
AI work, not human-reviewed; Lean is the referee.

Source (positive.md §3): "For any positive semidefinite matrix `B` of trace one put `u_x=√B_{xx}`.
Then `Tr(BT^⊤T) ≤ ‖Tu‖² ≤ C(Tr(BL)+max_{η≥0,‖η‖_2≤√Θ}Tr(Bη))` by `|B_{xy}|≤u_xu_y` and the signs
of the entries. Apply bilinear minimax on the two compact convex sets to obtain a common `η` with
`T^⊤T≼C(L+η)`."

## Proof

`C = C_T`. Mathlib's `Sion.exists_isSaddlePointOn` (ℝ-valued saddle-point form) is applied to
* the min player `X = {η : V → ℝ | η ≥ 0, Σ η² ≤ Θ}` (`mmsion_etaSet`),
* the max player `Y = {B : V → V → ℝ | B_xx ≥ 0, B_xy² ≤ B_xx B_yy, Σ_x B_xx ≤ 1}`
  (`mmsion_bSet`; a relaxation of the trace-one spectraplex that keeps exactly the properties used
  by the source sentence, namely the `2×2` minor bound `|B_xy| ≤ u_x u_y`; it is convex by
  `mmsion_cross`, closed, contained in the box `[-1,1]^{V×V}`, and contains `B = 0`, so no case
  split on `V = ∅` or `Θ = 0` is needed),
* the bilinear payoff `f(η,B) = Σ_{x,y} B_xy (M_xy − C_T L_xy) − C_T Σ_x η_x B_xx`
  (`mmsion_pay`), `M = T^⊤T` (`mmsion_gram`), `L = 1 − P₀` (`1 − SCGen.holdP0 G d`).
Continuity is `fun_prop`; quasi-convexity/concavity come from affinity (`mmsion_pay_eta_comb`,
`mmsion_pay_B_comb`).

`max_B min_η f ≤ 0` (`mmsion_min_le`): for `B ∈ Y`, `u = √diag B`, and the Cauchy–Schwarz maximizer
`η = √Θ · diag B / ‖diag B‖₂`, one has `Σ B M ≤ ‖Tu‖²` (`T ≥ 0`, `|B_xy| ≤ u_x u_y`),
`𝓔(u) ≤ Σ B L` (off-diagonal entries of `L` are `−P₀ ≤ 0`, `SCTransport.holdP0_nonneg`),
`Σ η B_xx = √Θ ‖u²‖₂`; the first clause of `IsF6` at `u` closes it. The saddle inequality at
`B = c g g^⊤`, `c = 1/(1 + Σ g²)`, gives `‖Tg‖² ≤ C_T(𝓔(g) + Σ η g²)`.

## Reused

Mathlib: `Sion.exists_isSaddlePointOn`, `IsSaddlePointOn`, `ConvexOn.quasiconvexOn`,
`ConcaveOn.quasiconcaveOn`, `Continuous.lowerSemicontinuous`, `Continuous.upperSemicontinuous`,
`LowerSemicontinuous.lowerSemicontinuousOn`, `UpperSemicontinuous.upperSemicontinuousOn`,
`isCompact_univ_pi`, `isCompact_Icc`, `IsCompact.of_isClosed_subset`, `isClosed_le`,
`isClosed_iInter`, `Real.abs_le_sqrt`, `Real.sqrt_mul`, `Real.mul_self_sqrt`, `Real.sq_sqrt`,
`Finset.sum_mul_sum`, `Finset.single_le_sum`, `sq_le_one_iff_abs_le_one`, `mul_self_lt_mul_self`,
`mul_le_mul_of_nonpos_right`. Root: `SCTransport.holdP0_nonneg` (`SCTransportN_res`),
`SCGen.energyP0`, `SCGen.holdP0`. Plan modules: `IsF6`, `rowAp`, `PosMMSionStmt`.

All helper names carry the prefix `mmsion_` (namespace `CritFPTAS.SCPositive.MMSionAux`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

namespace MMSionAux

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The two strategy sets -/

/-- The potentials `{η ≥ 0, Σ η² ≤ Θ}` (min player). -/
def mmsion_etaSet (Θ : ℝ) : Set (V → ℝ) := {η | (∀ x, 0 ≤ η x) ∧ ∑ x, η x ^ 2 ≤ Θ}

/-- The relaxed spectraplex (max player): nonnegative diagonal, `2×2` minors, trace at most one. -/
def mmsion_bSet : Set (V → V → ℝ) :=
  {B | (∀ x, 0 ≤ B x x) ∧ (∀ x y, B x y ^ 2 ≤ B x x * B y y) ∧ ∑ x, B x x ≤ 1}

/-- The bilinear payoff `Σ_{x,y} B_xy N_xy − C_T Σ_x η_x B_xx`. -/
def mmsion_pay (N : V → V → ℝ) (CT : ℝ) (η : V → ℝ) (B : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, B x y * N x y - CT * ∑ x, η x * B x x

/-- The Gram matrix `M = T^⊤T`. -/
def mmsion_gram {ι : Type} [Fintype ι] (T : ι → V → ℝ) (x y : V) : ℝ := ∑ i, T i x * T i y

lemma mmsion_etaSet_convex (Θ : ℝ) : Convex ℝ (mmsion_etaSet (V := V) Θ) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab
  simp only [mmsion_etaSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun x => add_nonneg (mul_nonneg ha (h₁.1 x)) (mul_nonneg hb (h₂.1 x)), ?_⟩
  have key : ∀ x, (a * η₁ x + b * η₂ x) ^ 2 ≤ a * η₁ x ^ 2 + b * η₂ x ^ 2 := by
    intro x
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (η₁ x - η₂ x))]
  calc ∑ x, (a * η₁ x + b * η₂ x) ^ 2 ≤ ∑ x, (a * η₁ x ^ 2 + b * η₂ x ^ 2) :=
        sum_le_sum fun x _ => key x
    _ = a * ∑ x, η₁ x ^ 2 + b * ∑ x, η₂ x ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ a * Θ + b * Θ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
    _ = Θ := by rw [← add_mul, hab, one_mul]

lemma mmsion_etaSet_closed (Θ : ℝ) : IsClosed (mmsion_etaSet (V := V) Θ) := by
  have h1 : IsClosed {η : V → ℝ | ∀ x, 0 ≤ η x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {η : V → ℝ | ∑ x, η x ^ 2 ≤ Θ} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

lemma mmsion_etaSet_compact (Θ : ℝ) : IsCompact (mmsion_etaSet (V := V) Θ) := by
  refine (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := Real.sqrt Θ))).of_isClosed_subset
    (mmsion_etaSet_closed Θ) ?_
  intro η hη
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  intro x
  refine ⟨hη.1 x, ?_⟩
  have : η x ^ 2 ≤ Θ :=
    le_trans (single_le_sum (f := fun x => η x ^ 2) (fun y _ => sq_nonneg (η y)) (mem_univ x)) hη.2
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt this)

lemma mmsion_bSet_closed : IsClosed (mmsion_bSet (V := V)) := by
  have h1 : IsClosed {B : V → V → ℝ | ∀ x, 0 ≤ B x x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {B : V → V → ℝ | ∀ x y, B x y ^ 2 ≤ B x x * B y y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {B : V → V → ℝ | ∑ x, B x x ≤ 1} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

lemma mmsion_bSet_diag_le {B : V → V → ℝ} (hB : B ∈ mmsion_bSet) (x : V) : B x x ≤ 1 :=
  le_trans (single_le_sum (f := fun x => B x x) (fun y _ => hB.1 y) (mem_univ x)) hB.2.2

lemma mmsion_bSet_compact : IsCompact (mmsion_bSet (V := V)) := by
  refine (isCompact_univ_pi (fun _ : V => isCompact_univ_pi
    (fun _ : V => isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).of_isClosed_subset mmsion_bSet_closed ?_
  intro B hB
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  intro x y
  have h1 := mmsion_bSet_diag_le hB x
  have h2 := mmsion_bSet_diag_le hB y
  have h3 : B x y ^ 2 ≤ 1 :=
    le_trans (hB.2.1 x y) (by nlinarith [hB.1 x, hB.1 y, mul_nonneg (hB.1 x) (sub_nonneg.mpr h2)])
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h3)

/-- The `2×2` cone is convex: the cross term. -/
lemma mmsion_cross (p₁ q₁ c₁ p₂ q₂ c₂ : ℝ) (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂)
    (hq₂ : 0 ≤ q₂) (h₁ : c₁ ^ 2 ≤ p₁ * q₁) (h₂ : c₂ ^ 2 ≤ p₂ * q₂) :
    2 * (c₁ * c₂) ≤ p₁ * q₂ + p₂ * q₁ := by
  have e1 : (c₁ * c₂) ^ 2 ≤ (p₁ * q₁) * (p₂ * q₂) := by
    rw [mul_pow]; exact mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg hp₁ hq₁)
  have e2 : 4 * ((p₁ * q₁) * (p₂ * q₂)) ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 := by
    nlinarith [sq_nonneg (p₁ * q₂ - p₂ * q₁)]
  have hs : 0 ≤ p₁ * q₂ + p₂ * q₁ := by positivity
  by_contra hlt
  have := mul_self_lt_mul_self hs (not_le.mp hlt)
  nlinarith

lemma mmsion_bSet_convex : Convex ℝ (mmsion_bSet (V := V)) := by
  intro B₁ h₁ B₂ h₂ a b ha hb hab
  simp only [mmsion_bSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun x => add_nonneg (mul_nonneg ha (h₁.1 x)) (mul_nonneg hb (h₂.1 x)), fun x y => ?_, ?_⟩
  · have hc := mmsion_cross (B₁ x x) (B₁ y y) (B₁ x y) (B₂ x x) (B₂ y y) (B₂ x y) (h₁.1 x)
      (h₁.1 y) (h₂.1 x) (h₂.1 y) (h₁.2.1 x y) (h₂.2.1 x y)
    have e : (a * B₁ x y + b * B₂ x y) ^ 2 = a ^ 2 * B₁ x y ^ 2 +
        a * b * (2 * (B₁ x y * B₂ x y)) + b ^ 2 * B₂ x y ^ 2 := by ring
    have e2 : (a * B₁ x x + b * B₂ x x) * (a * B₁ y y + b * B₂ y y) =
        a ^ 2 * (B₁ x x * B₁ y y) + a * b * (B₁ x x * B₂ y y + B₂ x x * B₁ y y) +
          b ^ 2 * (B₂ x x * B₂ y y) := by ring
    rw [e, e2]
    have hab0 : 0 ≤ a * b := mul_nonneg ha hb
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 x y) (sq_nonneg a))
      (mul_le_mul_of_nonneg_left hc hab0)) (mul_le_mul_of_nonneg_left (h₂.2.1 x y) (sq_nonneg b))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    calc a * ∑ x, B₁ x x + b * ∑ x, B₂ x x ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2.2 ha) (mul_le_mul_of_nonneg_left h₂.2.2 hb)
      _ = 1 := by linarith

/-! ### The payoff: continuity and (quasi-)convexity -/

lemma mmsion_pay_cont_eta (N : V → V → ℝ) (CT : ℝ) (B : V → V → ℝ) :
    Continuous fun η : V → ℝ => mmsion_pay N CT η B := by
  unfold mmsion_pay; fun_prop

lemma mmsion_pay_cont_B (N : V → V → ℝ) (CT : ℝ) (η : V → ℝ) :
    Continuous fun B : V → V → ℝ => mmsion_pay N CT η B := by
  unfold mmsion_pay; fun_prop

lemma mmsion_pay_eta_comb (N : V → V → ℝ) (CT : ℝ) (B : V → V → ℝ) (η₁ η₂ : V → ℝ) (a b : ℝ)
    (hab : a + b = 1) :
    mmsion_pay N CT (a • η₁ + b • η₂) B = a * mmsion_pay N CT η₁ B + b * mmsion_pay N CT η₂ B := by
  unfold mmsion_pay
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : ∑ x, (a * η₁ x + b * η₂ x) * B x x =
      a * ∑ x, η₁ x * B x x + b * ∑ x, η₂ x * B x x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e]
  set K := ∑ x, ∑ y, B x y * N x y
  linear_combination (-K) * hab

lemma mmsion_pay_B_comb (N : V → V → ℝ) (CT : ℝ) (η : V → ℝ) (B₁ B₂ : V → V → ℝ) (a b : ℝ) :
    mmsion_pay N CT η (a • B₁ + b • B₂) = a * mmsion_pay N CT η B₁ + b * mmsion_pay N CT η B₂ := by
  unfold mmsion_pay
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ x, ∑ y, (a * B₁ x y + b * B₂ x y) * N x y =
      a * ∑ x, ∑ y, B₁ x y * N x y + b * ∑ x, ∑ y, B₂ x y * N x y := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, η x * (a * B₁ x x + b * B₂ x x) =
      a * ∑ x, η x * B₁ x x + b * ∑ x, η x * B₂ x x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e1, e2]; ring

lemma mmsion_pay_quasi_eta (N : V → V → ℝ) (CT : ℝ) (B : V → V → ℝ) (Θ : ℝ) :
    QuasiconvexOn ℝ (mmsion_etaSet Θ) fun η => mmsion_pay N CT η B :=
  ConvexOn.quasiconvexOn ⟨mmsion_etaSet_convex Θ, fun η₁ _ η₂ _ a b _ _ hab => by
    simp only [smul_eq_mul]; exact le_of_eq (mmsion_pay_eta_comb N CT B η₁ η₂ a b hab)⟩

lemma mmsion_pay_quasi_B (N : V → V → ℝ) (CT : ℝ) (η : V → ℝ) :
    QuasiconcaveOn ℝ mmsion_bSet fun B => mmsion_pay N CT η B :=
  ConcaveOn.quasiconcaveOn ⟨mmsion_bSet_convex, fun B₁ _ B₂ _ a b _ _ _ => by
    simp only [smul_eq_mul]; exact ge_of_eq (mmsion_pay_B_comb N CT η B₁ B₂ a b)⟩

/-! ### Quadratic-form identities -/

lemma mmsion_rowAp_sq {ι : Type} [Fintype ι] (T : ι → V → ℝ) (u : V → ℝ) :
    ∑ i, rowAp T u i ^ 2 = ∑ x, ∑ y, u x * u y * mmsion_gram T x y := by
  have h1 : ∀ i, rowAp T u i ^ 2 = ∑ x, ∑ y, T i x * u x * (T i y * u y) := by
    intro i; rw [rowAp, sq, Finset.sum_mul_sum]
  simp_rw [h1, mmsion_gram, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

lemma mmsion_energy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (u : V → ℝ) :
    SCGen.energyP0 G d u = ∑ x, ∑ y, u x * u y * (1 - SCGen.holdP0 G d) x y := by
  unfold SCGen.energyP0
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma mmsion_L_offdiag (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x y : V} (hxy : x ≠ y) :
    (1 - SCGen.holdP0 G d) x y ≤ 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply_ne hxy, zero_sub, neg_nonpos]
  exact SCTransport.holdP0_nonneg G hdeg x y

/-! ### `max_B min_η f ≤ 0` -/

lemma mmsion_min_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {CT Θ : ℝ} (hCT : 0 ≤ CT)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hΘ : 0 ≤ Θ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ι → V → ℝ) (hF6 : IsF6 G d CT Θ T) {B : V → V → ℝ} (hB : B ∈ mmsion_bSet) :
    ∃ η ∈ mmsion_etaSet Θ,
      mmsion_pay (fun x y => mmsion_gram T x y - CT * (1 - SCGen.holdP0 G d) x y) CT η B ≤ 0 := by
  obtain ⟨hB0, hB2, hB1⟩ := hB
  set u : V → ℝ := fun x => Real.sqrt (B x x) with hu
  set s : ℝ := Real.sqrt (∑ x, B x x ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ x, B x x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  set η : V → ℝ := fun x => Real.sqrt Θ / s * B x x with hη
  have hc0 : 0 ≤ Real.sqrt Θ / s := div_nonneg (Real.sqrt_nonneg _) hs0
  -- the maximizer
  have hηmem : η ∈ mmsion_etaSet Θ := by
    refine ⟨fun x => mul_nonneg hc0 (hB0 x), ?_⟩
    have e : ∑ x, η x ^ 2 = (Real.sqrt Θ / s) ^ 2 * s ^ 2 := by
      rw [hs2, mul_sum]; exact sum_congr rfl fun x _ => by rw [hη]; ring
    rw [e]
    by_cases h0 : s = 0
    · rw [h0]; simp [hΘ]
    · rw [div_pow, Real.sq_sqrt hΘ, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
  have hηB : ∑ x, η x * B x x = Real.sqrt Θ * s := by
    have e : ∑ x, η x * B x x = (Real.sqrt Θ / s) * s ^ 2 := by
      rw [hs2, mul_sum]; exact sum_congr rfl fun x _ => by rw [hη]; ring
    rw [e]
    by_cases h0 : s = 0
    · rw [h0]; simp
    · field_simp
  -- the `u` side of `IsF6`
  have hu4 : Real.sqrt (∑ x, u x ^ 4) = s := by
    rw [hs]; congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [hu]
    have : Real.sqrt (B x x) ^ 4 = (Real.sqrt (B x x) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (hB0 x)]
  have hBu : ∀ x y, B x y ≤ u x * u y := by
    intro x y
    have h1 : |B x y| ≤ Real.sqrt (B x x * B y y) := Real.abs_le_sqrt (hB2 x y)
    rw [Real.sqrt_mul (hB0 x)] at h1
    exact le_trans (le_abs_self _) h1
  have hM : ∑ x, ∑ y, B x y * mmsion_gram T x y ≤ ∑ i, rowAp T u i ^ 2 := by
    rw [mmsion_rowAp_sq]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hg : 0 ≤ mmsion_gram T x y :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hF6.1 i x) (hF6.1 i y)
    exact mul_le_mul_of_nonneg_right (hBu x y) hg
  have hL : SCGen.energyP0 G d u ≤ ∑ x, ∑ y, B x y * (1 - SCGen.holdP0 G d) x y := by
    rw [mmsion_energy_eq]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      rw [hu]; simp only
      rw [Real.mul_self_sqrt (hB0 x)]
    · exact mul_le_mul_of_nonpos_right (hBu x y) (mmsion_L_offdiag G hdeg hxy)
  have hF := hF6.2.1 u
  rw [hu4] at hF
  refine ⟨η, hηmem, ?_⟩
  unfold mmsion_pay
  have esplit : ∑ x, ∑ y, B x y * (mmsion_gram T x y - CT * (1 - SCGen.holdP0 G d) x y) =
      ∑ x, ∑ y, B x y * mmsion_gram T x y -
        CT * ∑ x, ∑ y, B x y * (1 - SCGen.holdP0 G d) x y := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [esplit, hηB]
  have := mul_le_mul_of_nonneg_left hL hCT
  nlinarith

/-! ### The minimax step -/

lemma mmsion_main (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {CT Θ : ℝ} (hCT : 0 ≤ CT)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hΘ : 0 ≤ Θ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ι → V → ℝ) (hF6 : IsF6 G d CT Θ T) :
    ∃ η ∈ mmsion_etaSet Θ, ∀ g : V → ℝ,
      ∑ i, rowAp T g i ^ 2 ≤ CT * (SCGen.energyP0 G d g + ∑ x, η x * g x ^ 2) := by
  set N : V → V → ℝ := fun x y => mmsion_gram T x y - CT * (1 - SCGen.holdP0 G d) x y with hN
  have neX : (mmsion_etaSet (V := V) Θ).Nonempty := ⟨0, fun _ => le_rfl, by simp [hΘ]⟩
  have neY : (mmsion_bSet (V := V)).Nonempty := ⟨0, fun _ => le_rfl, fun _ _ => by simp, by simp⟩
  obtain ⟨η₀, hη₀, B₀, hB₀, hsad⟩ := Sion.exists_isSaddlePointOn
    (f := fun η B => mmsion_pay N CT η B) neX (mmsion_etaSet_convex Θ) (mmsion_etaSet_compact Θ)
    (fun B _ => (mmsion_pay_cont_eta N CT B).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun B _ => mmsion_pay_quasi_eta N CT B Θ)
    mmsion_bSet_convex neY mmsion_bSet_compact
    (fun η _ => (mmsion_pay_cont_B N CT η).upperSemicontinuous.upperSemicontinuousOn _)
    (fun η _ => mmsion_pay_quasi_B N CT η)
  obtain ⟨η₁, hη₁, h₁⟩ := mmsion_min_le G d hCT hdeg hΘ T hF6 hB₀
  have hall : ∀ B ∈ mmsion_bSet, mmsion_pay N CT η₀ B ≤ 0 :=
    fun B hB => le_trans (hsad η₁ hη₁ B hB) h₁
  refine ⟨η₀, hη₀, fun g => ?_⟩
  set S : ℝ := ∑ x, g x ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  set c : ℝ := 1 / (1 + S) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set Bg : V → V → ℝ := fun x y => c * (g x * g y) with hBg
  have hBgmem : Bg ∈ mmsion_bSet := by
    refine ⟨fun x => ?_, fun x y => ?_, ?_⟩
    · rw [hBg]; exact mul_nonneg hc0.le (mul_self_nonneg _)
    · rw [hBg]; exact le_of_eq (by ring)
    · rw [hBg]
      have e : ∑ x, c * (g x * g x) = c * S := by
        rw [hS, mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [e, hc, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
  have hpay := hall Bg hBgmem
  have epay : mmsion_pay N CT η₀ Bg = c * (∑ i, rowAp T g i ^ 2 -
      CT * (SCGen.energyP0 G d g + ∑ x, η₀ x * g x ^ 2)) := by
    unfold mmsion_pay
    rw [mmsion_rowAp_sq, mmsion_energy_eq]
    have e1 : ∑ x, ∑ y, Bg x y * N x y = c * (∑ x, ∑ y, g x * g y * mmsion_gram T x y -
        CT * ∑ x, ∑ y, g x * g y * (1 - SCGen.holdP0 G d) x y) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by rw [hBg, hN]; ring
    have e2 : ∑ x, η₀ x * Bg x x = c * ∑ x, η₀ x * g x ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hBg]; ring
    rw [e1, e2]; ring
  rw [epay] at hpay
  have := (mul_nonpos_iff_pos_imp_nonpos.mp hpay).1 hc0
  linarith

end MMSionAux

/-- **[MM-SION]** (positive.md §3: "For any positive semidefinite matrix `B` of trace one put
`u_x=√B_{xx}`. Then `Tr(BT^⊤T) ≤ ‖Tu‖² ≤ C(Tr(BL)+max_{η≥0,‖η‖_2≤√Θ}Tr(Bη))` by `|B_{xy}|≤u_xu_y`
and the signs of the entries. Apply bilinear minimax on the two compact convex sets to obtain a
common `η` with `T^⊤T≼C(L+η)`."). Proof with `C = C_T` by `Sion.exists_isSaddlePointOn`
(`MMSionAux.mmsion_main`). -/
theorem mm_sion_proof {d : ℕ} (hd : 2 ≤ d) : PosMMSionStmt d := by
  intro CT hCT
  refine ⟨CT, hCT, ?_⟩
  intro V _ _ G _ hdeg Θ hΘ ι _ _ T hF6
  obtain ⟨η, hηX, hη⟩ := MMSionAux.mmsion_main G d hCT hdeg hΘ T hF6
  exact ⟨η, hηX.1, hηX.2, hη⟩

end CritFPTAS.SCPositive
