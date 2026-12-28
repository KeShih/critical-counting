import CritFPTAS.CA1V2_P16K3_ReqFinePart
import CritFPTAS.CA1V2_P16K3_ReqRoleMode

/-! At fixed clipped terminal, sum the possible primary histories. A secondary
has no history to sum. The coefficient of each mode is fixed before the tube
is chosen. The geometric row measure and forecast value are left outside. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "β₀" => (D0.beta hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "ρ₀" => (ReqRead.rate hd ε h)
local notation "B₀" => (max (4:ℝ) (altCore.cperm hd ε h))
local notation "D₀" => (ReqWord.degree hd ε h σ₀)
local notation "P₀" => (ReqWord.pref hd ε σ₀)
local notation "L₀" => (plan hd Q ε h)
local notation "Z₀" => (zRadius hd ε h 0)
local notation "A₀" => (amplitude hd ε h 0)
local notation "a₂" => (aZ2 hd ε)

def rates : ReqSeries.Rates :=
  ⟨s₀,σ₀,β₀,thetaW d,B₀ * D₀,ReqWord.width hd ε,D0.gap d s₀⟩
local notation "R₀" => (rates hd ε h)

def foreLimit : ℝ :=
  let z := Real.exp σ₀ * Z₀ * (1 - Real.exp (-(a₂/2)))⁻¹ * ρ₀⁻¹
  let f := 2 + 2 * (Real.exp σ₀ * (1 - Real.exp (-(((D0.stops hd ε h).δW)/2)))⁻¹)
  1 + (d:ℝ) * (z + f * A₀)

def rowC : ℝ := shortC hd ε h + Real.exp (17 * σ₀ + 2 * s₀) * foreLimit hd ε h
def C0 : ℝ := (1 + Real.exp 1 * P₀) * rowC hd ε h
local notation "C₁" => (rowC hd ε h)
local notation "C₀" => (C0 hd ε h)

def μ (q : D4.Inc d) : ℝ :=
  if q.1.ch = .fore then ReqFore.μ hd ε h q else ((d:ℝ)⁻¹)^MatJoint.length q.1
def vtx (q : D4.Inc d) : ℝ :=
  if q.1.ch = .fore then ReqFore.root hd Q ε h p x w η (pivot x q) else 1
def localPrice (M : ReqRole.Mode) : ℝ :=
  match M.code with
  | .inl (n,l,G,u,g,r) => ReqSeries.primaryPrice R₀ ν₀ (n+1) l G M.H u g r
  | .inr (H,u,g,r) => ReqSeries.secondaryPrice R₀ ν₀ H u g r
local notation "μ₀" => (μ hd ε h)
local notation "V₀" => (vtx hd Q ε h p x w η)
local notation "U₀" => (linePrice hd Q ε h p x w η)

theorem μ_nn (q : D4.Inc d) : 0 ≤ μ₀ q :=
  ite_nonneg (ReqFore.μ_nn ..) (pow_nonneg (by positivity) _)

theorem vtx_nn (q : D4.Inc d) : 0 ≤ V₀ q :=
  ite_nonneg (ReqFore.root_nn ..) zero_le_one

theorem fore_limit : ReqFore.total hd ε h ≤ foreLimit hd ε h := by
  have hδ : 0 < ((D0.stops hd ε h).δW) := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have J (r : ℝ) (hr : 0 < r) : 0 ≤ (1 - Real.exp (-(r/2)))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hr])))
  have hu := Real.exp_le_exp.mpr (D0.tube_le_fine hd ε h)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (zRadius_nn ..)) (J _ (aZ2_pos hd ε)))
      (inv_nonneg.mpr (rate_pos ..).le)
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (J _ hδ))
        (by norm_num))) (amplitude_nn ..)

theorem fore_limit_pos : 0 < foreLimit hd ε h :=
  (ReqFore.total_pos hd ε h).trans_le (fore_limit hd ε h)

theorem rowC_nn : 0 ≤ C₁ :=
  add_nonneg (shortC_nn hd ε h)
    (mul_nonneg (Real.exp_pos _).le (fore_limit_pos hd ε h).le)

theorem degree_nn : 0 ≤ D₀ := by
  have ht := optTilt_pos hd ε
  have hb : 0 ≤ ReqWord.frontBase hd ε h :=
    zero_le_one.trans (ReqWord.frontBase_one hd ε h)
  unfold ReqWord.degree
  dsimp only
  positivity

include h in
theorem pref_nn : 0 ≤ P₀ := by
  have ht := sub_pos.mpr (optTilt_lt_one hd ε h)
  unfold ReqWord.pref
  dsimp only
  positivity

theorem C0_nn : 0 ≤ C₀ :=
  mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le
    (pref_nn hd ε h))) (rowC_nn hd ε h)

theorem rateD_nn : 0 ≤ (R₀).D :=
  mul_nonneg (le_max_of_le_left (by norm_num : (0:ℝ) ≤ 4)) (degree_nn hd ε h)

theorem rates_ready : ReqSeries.Ready R₀ := by
  have hs := D0.small_pos hd h
  refine ⟨hs,show 0 < σ₀ by positivity,D0.beta_pos hd h,(thetaW_pos hd).le,
    rateD_nn hd ε h,?_,?_,ReqSeries.ratio_lt hs ?_⟩
  · change 8 * σ₀ ≤ s₀
    linarith only [hs]
  · change 4 * σ₀ ≤ β₀
    have he : s₀ * (64 * ((D0.cap hd ε:ℝ) + 1)) = β₀ :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hs,he,mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) (D0.cap hd ε))]
  · change thetaW d + 64 * s₀ ≤ 1
    have ha : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have ht := le_mul_of_one_le_right (thetaW_pos hd).le (Real.one_le_sqrt.mpr hd')
    linarith only [ha,ht,D0.small_le_early hd h]

theorem localPrice_nn (M : ReqRole.Mode) : 0 ≤ localPrice hd ε h M := by
  have ht : 0 ≤ (R₀).θ := (thetaW_pos hd).le
  have hD := rateD_nn hd ε h
  have hv := D0.tube_pos hd ε h
  unfold localPrice
  split
  · unfold ReqSeries.primaryPrice
    positivity
  · unfold ReqSeries.secondaryPrice
    positivity

def leg (q : D4.Inc d) := if q.1.ch = .fore then 0 else MatJoint.length q.1
def win (q : D4.Inc d) := if q.1.ch = .fore then 0 else (slotCode q).2.1
def dep (q : D4.Inc d) := if q.1.ch = .fore then 0 else (slotCode q).2.2

theorem line_le (H : ℕ) (q : D4.Inc d) :
    U₀ H q ≤ C₁ * Real.exp (3 * s₀ * H / 2 +
      ReqSeries.armCost R₀ (leg q) (win q) (dep q)) * μ₀ q * V₀ q := by
  have hs := D0.small_pos hd h
  by_cases hf : q.1.ch = .fore
  · simp only [linePrice,μ,vtx,leg,win,dep,hf,if_true,ReqSeries.armCost,
      Nat.cast_zero,mul_zero,sub_zero,add_zero]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (ReqFore.μ_nn ..)) (ReqFore.root_nn ..)
    rw [ReqFore.factor,mul_right_comm,
      show 3 * s₀ / 2 * H = 3 * s₀ * H / 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hw := D0.tube_le_fine hd ε h
    have he : ν₀ + 16 * σ₀ + 2 * s₀ ≤ 17 * σ₀ + 2 * s₀ := by linarith only [hw]

    exact (mul_le_mul (Real.exp_le_exp.mpr he) (fore_limit hd ε h)
      (ReqFore.total_pos ..).le (Real.exp_pos _).le).trans
        (le_add_of_nonneg_left (shortC_nn hd ε h))
  · simp only [linePrice,μ,vtx,leg,win,dep,if_neg hf,mul_one,shortPay]
    rw [Real.exp_add,mul_right_comm _ (((d:ℝ)⁻¹)^MatJoint.length q.1),← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (rowC_nn hd ε h))
      (Real.exp_pos _).le) (by positivity)
    · exact le_add_of_nonneg_right
        (mul_nonneg (Real.exp_pos _).le (fore_limit_pos hd ε h).le)
    · linarith only [mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) H)]

theorem one_first (H : ℕ) (b : OKind) :
    firstFactor hd ε h H b ≤ Real.exp (2 * s₀ * H) / Real.sqrt ν₀ := by
  unfold firstFactor
  split
  · exact le_rfl
  have ha : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs := D0.small_pos hd h
  have hν : ν₀ ≤ 1 := by
    linarith only [ha, D0.small_le_early hd h, D0.tube_le_fine hd ε h,
      mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d:ℝ))]
  rw [one_le_div (Real.sqrt_pos.mpr (D0.tube_pos hd ε h))]
  exact (Real.sqrt_le_one.mpr hν).trans (Real.one_le_exp (by positivity))

private theorem primary_calc (s ν B D θ P L e A y z : ℝ) (hv : 0 < ν)
    (n l G H : ℕ) :
    e * B^(n+1) * (P * (ν * D)^(n+1) *
      (θ * Real.exp (2*s))^l * Real.exp (-3*s*G)) *
      (Real.exp (2*s*H) / Real.sqrt ν) *
      (L * Real.exp (3*s*H/2+A) * y * z) =
    e * P * L * (Real.sqrt ν * (B*D) * (ν * (B*D))^n *
      θ^l * Real.exp (2*s*l - 3*s*G + 7*s*H/2+A)) * y * z := by
  have hv' := (Real.sqrt_pos.mpr hv).ne'
  have hr : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hv.le
  have he : Real.exp (2*s*l - 3*s*G + 7*s*H/2+A) =
      Real.exp (2*s)^l * Real.exp (-3*s*G) * Real.exp (2*s*H) * Real.exp (3*s*H/2+A) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,pow_succ B,pow_succ (ν*D)]
  simp only [mul_pow]
  apply (mul_right_cancel₀ hv')
  calc
    _ = e * P * L * ((B*D) * (ν^n * (B^n*D^n)) * θ^l *
        (Real.exp (2*s)^l * Real.exp (-3*s*G) * Real.exp (2*s*H) *
        Real.exp (3*s*H/2+A))) * y * z * ν := by field_simp
    _ = _ := by
      conv_lhs => arg 2; rw [← hr]
      ring

private theorem secondary_calc (s ν L A y z : ℝ) (H : ℕ) :
    Real.sqrt ν * Real.exp (-(2*s*H)) * (L * Real.exp (3*s*H/2+A) * y * z) =
      L * (Real.sqrt ν * Real.exp (-(s*H)/2+A)) * y * z := by
  rw [show -(s*H)/2+A = -(2*s*H) + (3*s*H/2+A) by ring, Real.exp_add (-(2*s*H))]
  ring

theorem primary_le (n l G H : ℕ) (q : D4.Inc d) :
    Real.exp 1 * B₀^(n+1) *
      (P₀ * (ν₀ * D₀)^(n+1) * optLRate hd ε ^ l * Real.exp (-3*s₀*G)) *
      (Real.exp (2*s₀*H) / Real.sqrt ν₀) * U₀ H q ≤
    C₀ * ReqSeries.primaryPrice R₀ ν₀ (n+1) l G H (leg q) (win q) (dep q) *
      μ₀ q * V₀ q := by
  have hp := pref_nn hd ε h
  have hb : 0 ≤ B₀ := le_max_of_le_left (by norm_num : (0:ℝ) ≤ 4)
  have ht := thetaW_pos hd
  have hv := D0.tube_pos hd ε h
  have hw := degree_nn hd ε h
  have hh : 0 ≤ optLRate hd ε := mul_nonneg ht.le (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (line_le hd Q ε h p x w η H q)
    (by positivity)).trans ?_
  refine (primary_calc s₀ ν₀ B₀ D₀ (thetaW d) P₀ C₁ (Real.exp 1)
    (ReqSeries.armCost R₀ (leg q) (win q) (dep q)) (μ₀ q) (V₀ q) hv n l G H).le.trans ?_
  have hn : 0 ≤ ReqSeries.primaryPrice R₀ ν₀ (n+1) l G H (leg q) (win q) (dep q) := by
    have hθ : 0 < (R₀).θ := ht
    have hD := rateD_nn hd ε h
    unfold ReqSeries.primaryPrice
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (rowC_nn hd ε h)) hn)
    (μ_nn hd ε h q)) (vtx_nn hd Q ε h p x w η q)

theorem secondary_le (H : ℕ) (q : D4.Inc d) :
    secondFactor hd ε h H * U₀ H q ≤
    C₀ * ReqSeries.secondaryPrice R₀ ν₀ H (leg q) (win q) (dep q) *
      μ₀ q * V₀ q := by
  refine (mul_le_mul_of_nonneg_left (line_le hd Q ε h p x w η H q)
    (show 0 ≤ secondFactor hd ε h H by unfold secondFactor; positivity)).trans ?_
  refine (secondary_calc s₀ ν₀ C₁ (ReqSeries.armCost R₀ (leg q) (win q) (dep q))
    (μ₀ q) (V₀ q) H).le.trans ?_
  have hc : C₁ ≤ C₀ :=
    le_mul_of_one_le_left (rowC_nn hd ε h)
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (pref_nn hd ε h)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
    (μ_nn hd ε h q)) (vtx_nn hd Q ε h p x w η q)

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
end
