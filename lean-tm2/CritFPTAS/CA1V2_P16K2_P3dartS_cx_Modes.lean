import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry
import CritFPTAS.CA1V2_P16K2_P3aDSt_cx
import CritFPTAS.CA1V2_P16K_P2_cx_Critical
import CritFPTAS.AHFourierCoef

/-!
# Signed tests for the frozen dart square

The support and the power of z can both be fixed in a necessary
condition for P3dartS. In particular, a large stopped-link product
gives an obstruction only after accounting for the other contributions
of the same cost to the same support. Use the root Fourier identity
and the exact support formula of TimeCX.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx

set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option autoImplicit false

/-- A uniform bound on a circle controls every signed coefficient,
including the case of repeated exponents. -/
theorem select_phase {α : Type*} (S : Finset α) (k : α → ℕ) (f : α → ℂ) (n : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖∑ i ∈ S.filter (fun i => k i = n), f i‖ ≤ ‖∑ i ∈ S, z ^ k i * f i‖ := by
  let N := S.sup k + n + 1
  have hn : n < N := by unfold N; omega
  have hp : 0 < N := by omega
  have : NeZero N := ⟨hp.ne'⟩
  let F := fun j : Fin N => ∑ i ∈ S, circPt N j ^ k i * f i
  obtain ⟨j,_,hmax⟩ := exists_max_image univ (fun j => ‖F j‖) univ_nonempty
  refine ⟨circPt N j,norm_circPt _ _,?_⟩
  have he : ∑ l : Fin N, (circPt N l)⁻¹ ^ n * F l =
      (N : ℂ) * ∑ i ∈ S.filter (fun i => k i = n), f i := by
    unfold F
    rw [sum_filter]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hk : k i < N := by
      have : k i ≤ S.sup k := le_sup hi
      unfold N
      omega
    have hg := sum_circ_inv_pow_mul_pow (1 : ℂ) one_ne_zero hk hn
    simp only [one_mul] at hg
    simp_rw [← mul_assoc]
    rw [← sum_mul,hg]
    split <;> simp
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0 : ℝ) < N)
  calc
    _ = ‖∑ l : Fin N, (circPt N l)⁻¹ ^ n * F l‖ := by rw [he,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ l : Fin N, ‖(circPt N l)⁻¹ ^ n * F l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin N, ‖F j‖ := by
      refine sum_le_sum fun l hl => ?_
      rw [norm_mul,norm_pow,norm_inv,norm_circPt,inv_one,one_pow,one_mul]
      exact hmax l hl
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

section Signed
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
set_option quotPrecheck false in
local notation "R₀" => (Real.exp (L₀).K.ν)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u)
local notation "S₀" => (TimeCX.onSupport hd Q ε h p x w)

def costIndex (γ : Γ) := D8.zGrade γ.1.1.2

def costCoeff (C : Connected.Piece (Site' x)) (n : ℕ) :=
  ∑ γ ∈ (S₀ C).filter (fun γ => costIndex hd Q ε h p x w γ = n), W₀ 1 v θ γ

lemma rescale (z : ℂ) (γ : Γ) :
    W₀ z v θ γ = z ^ costIndex hd Q ε h p x w γ * W₀ 1 v θ γ := by
  rw [TimeCX.factor_at hd Q ε h p x w η a u z v θ γ,
    TimeCX.factor_at hd Q ε h p x w η a u 1 v θ γ]
  simp only [TimeCX.Table.factor, V2CX.Issue.grades, costIndex, one_pow, mul_one]
  ring

/-- On the outer circle there is a phase exposing any specified z-degree
of one exact support. The formula is uniform in u and in the sample. -/
theorem expose (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (C : Connected.Piece (Site' x)) (n : ℕ) :
    ∃ z : ℂ, ‖z‖ = R₀ ∧ R₀ ^ n * ‖costCoeff hd Q ε h p x w η a u v θ C n‖ ≤
      ‖Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val‖ := by
  obtain ⟨ζ,hζ,hs⟩ := select_phase (S₀ C) (costIndex hd Q ε h p x w) (W₀ R₀ v θ) n
  have hr : ‖(R₀ : ℂ)‖ = R₀ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine ⟨ζ * R₀,by rw [norm_mul,hζ,hr,one_mul],?_⟩
  rw [TimeCX.coeff_eq hd Q ε h p x w η a u _ v θ hx hw C]
  have he : (∑ γ ∈ (S₀ C).filter (fun γ => costIndex hd Q ε h p x w γ = n),
      W₀ R₀ v θ γ) = (R₀ : ℂ) ^ n * costCoeff hd Q ε h p x w η a u v θ C n := by
    rw [costCoeff,Finset.mul_sum]
    exact sum_congr rfl fun γ hγ => by
      rw [rescale hd Q ε h p x w η a u v θ R₀ γ,(mem_filter.mp hγ).2]
  rw [he,norm_mul,norm_pow,hr] at hs
  refine hs.trans_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl fun γ _ => ?_))
  rw [rescale hd Q ε h p x w η a u v θ R₀ γ,
    rescale hd Q ε h p x w η a u v θ (ζ * R₀) γ,mul_pow,mul_assoc]

def modeLoad (C : Connected.Piece (Site' x)) (n : ℕ) :=
  Real.exp (δ₀ * C.val.card) * (R₀ ^ n * ‖costCoeff hd Q ε h p x w η a u v θ C n‖)

set_option maxHeartbeats 1800000 in
theorem necessary (ht : P3dartS)
    (h2 : T2 hd ε h) (h3 : T3 hd ε h) (hx : OK (L₀).K ε p x)
    (hg : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hu : u ≠ 0) (hU : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (C : Connected.Piece (Site' x)) (q : D8.Dart x) (hq : Sum.inr q ∈ C.val) (n : ℕ) :
    SCCube.b20C δ₀ * modeLoad hd Q ε h p x w η a u v θ C n ^ 2 ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 := by
  obtain ⟨z,hz,hb⟩ := expose hd Q ε h p x w η a u v θ hx hw C n
  have hz' : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact Real.exp_pos _)
  refine le_trans ?_ (ht hd Q ε h p x h2 h3 hx hg hn u hu hU z hz' hz.le v hv w hw hm η hη a θ)
  refine mul_le_mul_of_nonneg_left ?_ (V2CX.b20_pos hd ε h).le
  let Z := optionalS hd Q ε h p x w η a u z v θ
  have hload : modeLoad hd Q ε h p x w η a u v θ C n ≤ load hd Q ε h p x w η a u z v θ q := by
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    let f (U : Connected.Piece (Site' x)) :=
      Real.exp (δ₀ * U.val.card) * ‖Connected.coeff Z U.val‖
    exact single_le_sum (s := univ.filter (fun U : Connected.Piece (Site' x) => Sum.inr q ∈ U.val))
      (f := f) (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (mem_filter.mpr ⟨mem_univ C,hq⟩)
  have hnn : 0 ≤ modeLoad hd Q ε h p x w η a u v θ C n :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (norm_nonneg _))
  exact (pow_le_pow_left₀ hnn hload 2).trans (single_le_sum
    (f := fun r => load hd Q ε h p x w η a u z v θ r ^ 2) (fun _ _ => sq_nonneg _) (mem_univ q))

/-- For a counterexample one can separate any subfamily of a fixed
support and cost. The error term here is the signed sum of its complement. -/
def excess (C : Connected.Piece (Site' x)) (n : ℕ) (A : Finset Γ) :=
  let T := (S₀ C).filter (fun γ => costIndex hd Q ε h p x w γ = n)
  max 0 (‖∑ γ ∈ T.filter (· ∈ A), W₀ 1 v θ γ‖ - ‖∑ γ ∈ T.filter (· ∉ A), W₀ 1 v θ γ‖)

lemma excess_le (C : Connected.Piece (Site' x)) (n : ℕ) (A : Finset Γ) :
    excess hd Q ε h p x w η a u v θ C n A ≤ ‖costCoeff hd Q ε h p x w η a u v θ C n‖ := by
  let T := (S₀ C).filter (fun γ => costIndex hd Q ε h p x w γ = n)
  refine max_le (norm_nonneg _) ?_
  change _ ≤ ‖∑ γ ∈ T, W₀ 1 v θ γ‖
  conv_rhs => rw [← sum_filter_add_sum_filter_not T (fun γ => γ ∈ A)]
  have htriangle (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ :=
    sub_le_iff_le_add.mpr (by simpa only [add_sub_cancel_right] using norm_sub_le (a + b) b)
  exact htriangle _ _

/-- A strict violation can be certified without finding phases or
giving bounds for any other powers of z. -/
theorem not_of_excess
    (h2 : T2 hd ε h) (h3 : T3 hd ε h) (hx : OK (L₀).K ε p x)
    (hg : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hu : u ≠ 0) (hU : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (C : Connected.Piece (Site' x)) (q : D8.Dart x) (hq : Sum.inr q ∈ C.val) (n : ℕ)
    (A : Finset Γ)
    (hbig : (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 <
      SCCube.b20C δ₀ * (Real.exp (δ₀ * C.val.card) *
        (R₀ ^ n * excess hd Q ε h p x w η a u v θ C n A)) ^ 2) :
    ¬ P3dartS := by
  intro ht
  refine hbig.not_ge (le_trans ?_ (necessary hd Q ε h p x w η a u v θ ht h2 h3 hx hg hn
    hu hU hv hw hm hη C q hq n))
  refine mul_le_mul_of_nonneg_left ?_ (V2CX.b20_pos hd ε h).le
  have hp := (Real.exp_pos (δ₀ * C.val.card)).le
  have hr := pow_nonneg (Real.exp_pos (L₀).K.ν).le n
  exact pow_le_pow_left₀ (mul_nonneg hp (mul_nonneg hr (le_max_left _ _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (excess_le hd Q ε h p x w η a u v θ C n A) hr) hp) _

end Signed

section Repetition
open Filter
local notation "hd₂" => (le_rfl : 2 ≤ (2:ℕ))

/-- The unweighted critical change of a vacant binary slot. -/
def changeAt (r : ℕ) :=
  |P2cx.Binary.root r - P2cx.Binary.root (r+1)|

lemma large_change {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) (N : ℕ) :
    ∃ r ≥ N, 1 < Real.exp ν ^ r * (b * changeAt r) := by
  obtain ⟨r,hr,hg⟩ := P2cx.Binary.unbounded ν hν (Real.exp ν / b) (by positivity) N
  refine ⟨r,hr,?_⟩
  rw [pow_succ, div_lt_iff₀ hb] at hg
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos ν).le
  rw [mul_one]
  exact hg.trans_eq (by unfold changeAt; ring)

/-- Any fixed prefactor and any polynomial score are allowed once the
per-link gain exceeds one. -/
lemma growth {b B c : ℝ} (hb : 1 < b) (hB : 0 < B) (hc : 0 < c) (A : ℝ) (l : ℕ) :
    ∀ᶠ k : ℕ in atTop, A * (1 + (k : ℝ) ^ l) < c * (B * b ^ k) ^ 2 := by
  have hq : 1 < b ^ 2 := by nlinarith
  have hlim : Tendsto (fun k : ℕ => A * (((k : ℝ) ^ 0 / (b ^ 2) ^ k) +
      ((k : ℝ) ^ l / (b ^ 2) ^ k))) atTop (nhds 0) := by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 0 hq).add
      (tendsto_pow_const_div_const_pow_of_one_lt l hq)).const_mul A
  filter_upwards [hlim.eventually (eventually_lt_nhds (show 0 < c * B ^ 2 by positivity))]
    with k hk
  rw [pow_zero, ← add_div, ← mul_div_assoc, div_lt_iff₀ (pow_pos (zero_lt_one.trans hq) k)] at hk
  rwa [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul, ← mul_assoc]

/-- A geometric realization test. At depth r a surviving signed group
of k links may lose a factor B depending arbitrarily on r and a fixed
factor b per link. Neither the z radius nor the support price enters the
test. All other placements of the same cost and support enter the error
in `excess`. Only a polynomial bound on the actual score is needed. -/
def Repeated {m : ℕ} (Q : Quadrature 2 m) (ε : ℝ) (h : 0 < ε) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∃ A B : ℝ, 0 < B ∧ ∃ l : ℕ, ∀ᶠ k : ℕ in atTop,
    ∃ (p : Par) (x : Instc 2) (w : Word 2 x.t) (η : D6.Sample (plan hd₂ Q ε h) p x)
      (a : D7.Cover (plan hd₂ Q ε h) p x) (u : U3) (v : ℂ) (θ : Fin x.t → Fin m)
      (C : Connected.Piece (Site' x)) (q : D8.Dart x) (n : ℕ)
      (F : Finset (CutOptComp hd₂ Q ε h p x w)),
    OK (plan hd₂ Q ε h).K ε p x ∧ (plan hd₂ Q ε h).block.g < x.t ∧ x.t < x.P.S.card ∧
    u ≠ 0 ∧ (∀ j, ‖u j‖ ≤ (plan hd₂ Q ε h).K.ρu) ∧ v ∈ InterpLog.tube (plan hd₂ Q ε h).K.rv ∧
    x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧ η.1 ∈ indepSets x.P.G x.P.S ∧ Sum.inr q ∈ C.val ∧
    r * k ≤ n ∧ B * (b * changeAt r) ^ k ≤ excess hd₂ Q ε h p x w η a u v θ C n F ∧
    scoreE hd₂ Q ε h p x w η a ≤ A * (1 + (k : ℝ) ^ l)

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance in
/-- A repeated vacancy obstruction would invalidate the unnormalized
dart square. The existence of suitable matrix placements and control
of the same-cost remainder are explicit hypotheses in `Repeated`. -/
theorem not_of_repeated {m : ℕ} {Q : Quadrature 2 m} {ε : ℝ} {h : 0 < ε}
    (h2 : T2 hd₂ ε h) (h3 : T3 hd₂ ε h) (H : Repeated Q ε h) : ¬ P3dartS := by
  obtain ⟨b,hb,H⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let ν := D0.tube hd₂ ε h
  have hν : 0 < ν := D0.tube_pos hd₂ ε h
  obtain ⟨r,hr,hgain⟩ := large_change hν hb N
  obtain ⟨A,B,hB,l,hfam⟩ := hN r hr
  let χ := (D0.tolerance hd₂ ε h).χ
  have hχ : 0 < χ := (D0.tolerance_pos hd₂ ε h).1
  have hc := V2CX.b20_pos hd₂ ε h
  obtain ⟨k,hk,p,x,w,η,a,u,v,θ,C,q,n,F,hx,hg,hn,hu,hU,hv,hw,hm,hη,hq,hn',hlo,hsc⟩ :=
    ((growth hgain hB hc (χ * A / 8) l).and hfam).exists
  refine not_of_excess hd₂ Q ε h p x w η a u v θ h2 h3 hx hg hn hu hU hv hw hm hη C q hq n F ?_
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsc hχ.le)
    (show (0:ℝ) ≤ 8 by norm_num)
  rw [← mul_assoc, mul_div_right_comm (χ * A)] at hupper
  refine (hupper.trans_lt hk).trans_le (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hb' : 0 ≤ b * changeAt r := mul_nonneg hb.le (abs_nonneg _)
  have ht := mul_nonneg hB.le (pow_nonneg hb' k)
  have hr' := Real.one_le_exp hν.le
  refine pow_le_pow_left₀ (mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hgain.le) k)) ?_ _
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (pow_nonneg
    (zero_le_one.trans hr') _) (ht.trans hlo))
      (Real.one_le_exp (mul_nonneg (δK_pos hd₂ ε h).le (Nat.cast_nonneg _))))
  rw [mul_pow (Real.exp ν ^ r), ← pow_mul, mul_left_comm B]
  exact mul_le_mul (pow_le_pow_right₀ hr' hn') hlo ht (pow_nonneg (zero_le_one.trans hr') _)

end Repetition
end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
end
