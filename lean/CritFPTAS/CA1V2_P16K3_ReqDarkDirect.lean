import CritFPTAS.CA1V2_P16K3_ReqDarkSplit

/-! Charge the selected stop at its own site, independently of the remaining
front gaps. All the columns use the same preassigned cap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m t : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "P₀" => (selfPaid hd Q ε h p x w η a v H₀ G)
local notation "Z₀" => (Pick d x.t)
local notation "Y₀" => (CanonComp d x.t)

local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α G)


open ReqStop
variable (rates : Factors)
variable (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
variable (b : ℕ → ℝ)
local notation "ν₀" => (D0.tube hd ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "eu₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "Y₁" => (scoreEOf hd Q ε h p x eu₀ w η a)
local notation "B₁" => (ReqRead.Kernel.total hd ε h * (d : ℝ))


local notation "r₁" => (Real.sqrt ν₀)

/-- The cap is chosen before specifying the quadrature and the instance. -/
def directCap (C : Factors) : ℝ := min 1 ((payment hd ε h C)^2)

theorem directCap_pos (C : Factors) : 0 < directCap hd ε h C :=
  lt_min one_pos (pow_pos (payment_pos hd ε h C) _)

theorem direct_cap (C : Factors) (hc : ν₀ ≤ directCap hd ε h C) :
    ν₀ ≤ r₁ ∧ r₁ * mixed hd ε h C ≤ χ₀ / 32 ∧
      r₁ * (linear hd ε h C + mixed hd ε h C / 2) ≤ 1 := by
  have hn := (D0.tube_pos hd ε h).le
  have h₁ : ν₀ ≤ 1 := hc.trans (min_le_left _ _)
  have hp : r₁ ≤ payment hd ε h C :=
    (Real.sqrt_le_iff.mpr ⟨(payment_pos hd ε h C).le,hc.trans (min_le_right _ _)⟩)
  have hab (a b : ℝ) (h : r₁ ≤ b / (1 + |a|)) : r₁ * a ≤ b :=
    (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_left zero_le_one))
      (Real.sqrt_nonneg _)).trans ((le_div_iff₀ (by positivity : (0:ℝ) < 1 + |a|)).mp h)
  refine ⟨?_,hab _ _ (hp.trans (min_le_left _ _)),hab _ _ (hp.trans (min_le_right _ _))⟩
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt hn, sq]; exact mul_le_of_le_one_right hn h₁)
    (Real.sqrt_nonneg _)

/-- Sum once over actual sites, independently of the front profiles. -/
theorem column_site {t : ℕ} {ι : Type*} (S A : Finset ι)
    (site : ι → Finset (Fin (t+1))) (P F : ι → ℝ) (V : ℕ → ℝ)
    (hS : S ⊆ A) (hF : ∀ γ ∈ A, 0 ≤ F γ) (hV : ∀ i, 0 ≤ V i)
    {a B Z : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h₁ : (∑ i ∈ range (t+1), V i ^ 2) ≤ Z)
    (h₂ : (∑ i, (∑ γ ∈ A with i ∈ site γ, F γ)^2) ≤ (a * B)^2)
    (hpay : ∀ γ ∈ S, ∃ i ∈ site γ, a * P γ ≤ V i.val * F γ) :
    ∑ γ ∈ S, P γ ≤ B * Real.sqrt Z := by
  let L (i : Fin (t+1)) := ∑ γ ∈ A with i ∈ site γ, F γ
  have hl : (∑ i : Fin (t+1), V i.val ^ 2) ≤ Z := by
    rw [Fin.sum_univ_eq_sum_range (fun i => V i ^ 2)]
    exact h₁
  apply le_of_mul_le_mul_left _ ha
  rw [mul_sum]
  refine le_trans (b := ∑ i : Fin (t+1), V i.val * L i) ?_ ?_
  · unfold L
    simp only [mul_sum,sum_filter,mul_ite,mul_zero]
    rw [sum_comm]
    have hn (γ) (hγ : γ ∈ A) (i : Fin (t+1)) :
        0 ≤ if i ∈ site γ then V i.val * F γ else 0 :=
      ite_nonneg (mul_nonneg (hV _) (hF γ hγ)) le_rfl
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hS
      (fun γ hγ _ => sum_nonneg (fun i _ => hn γ hγ i)))
    intro γ hγ
    obtain ⟨i,hi,hh⟩ := hpay γ hγ
    refine le_trans ?_ (single_le_sum (f := fun j : Fin (t+1) =>
      if j ∈ site γ then V j.val * F γ else 0) (fun j _ => hn γ (hS hγ) j) (mem_univ i))
    exact hh.trans_eq (if_pos hi).symm
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i : Fin (t+1) => V i.val) L).trans ?_
  rw [← mul_assoc, mul_comm (a * B)]
  exact mul_le_mul (Real.sqrt_le_sqrt hl)
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg ha.le hB,h₂⟩) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem direct_real (E J c ν L D : ℝ)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hD : 0 ≤ ν * D)
    (ha : ν * D ≤ c / 32) (hb : ν * (L + D / 2) ≤ 1) :
    ν * (L * J + D * Real.sqrt E * Real.sqrt J) ≤ c * E / 64 + J := by
  have hsq : 2 * Real.sqrt E * Real.sqrt J ≤ E + J := by
    have hs := sq_nonneg (Real.sqrt E - Real.sqrt J)
    rw [sub_sq, Real.sq_sqrt hE, Real.sq_sqrt hJ] at hs
    linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_left hsq hD,
    mul_le_mul_of_nonneg_right ha hE,mul_le_mul_of_nonneg_right hb hJ]

private theorem direct_channels (C : Factors) (E J : ℝ) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hc : ν₀ ≤ directCap hd ε h C) :
    C.stop * r₁ * Real.sqrt E * Real.sqrt (stopCoef hd ε h * J) +
    C.fore * ν₀ * (B₁ * J) +
    matMultiplicity d * (C.mat * ν₀) * matFactor hd ε * (B₁ * J) +
    C.arm * r₁ * Real.sqrt E * Real.sqrt (scalarTotal hd ε h * J) ≤ χ₀ * E / 64 + J := by
  obtain ⟨hn,ha,hb⟩ := direct_cap hd ε h C hc
  have hD : 0 ≤ r₁ * mixed hd ε h C := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg C.stop_nn (Real.sqrt_nonneg _))
      (mul_nonneg C.arm_nn (Real.sqrt_nonneg _)))
  have hL : 0 ≤ linear hd ε h C :=
    mul_nonneg (mul_nonneg (ReqRead.Kernel.total_nn hd ε h) (Nat.cast_nonneg _))
      (add_nonneg C.fore_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C.mat_nn)
        (Real.exp_pos _).le))
  refine le_trans ?_ (direct_real E J χ₀ r₁ _ _ hE hJ hD ha hb)
  rw [Real.sqrt_mul (stopCoef_nn hd ε h),Real.sqrt_mul (scalarTotal_nn hd ε h)]
  have hh := mul_le_mul_of_nonneg_right hn (mul_nonneg hL hJ)
  unfold linear at hh
  unfold linear mixed
  linarith only [hh]

local notation "a₁" => (stopChange hd ε h)

def Direct (C : Factors) (F : CanonComp d x.t → ℝ) : Prop :=
  (∀ V, StopColumn hd Q ε h p x w η G V →
    ∀ γ ∈ stops x S z, ∃ i ∈ Chosen.time L₀ γ, a₁ * P₀ γ ≤ V i.val * F γ) ∧
  ForeBudget hd Q ε h p x w η a α (forecasts x S z) z (C.fore * ν₀) ∧
  MatBudget hd Q ε h p x w η a α (matrices x S z) z (C.mat * ν₀) ∧
  ArmBudget hd Q ε h p x w η a α (scalars x S z) z (C.arm * r₁) Y₁

include hx ht hw in
theorem sum_direct (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u) (hE : 0 ≤ Y₁)
    (C : Factors) (hc : ν₀ ≤ directCap hd ε h C) (ha : 0 < a₁)
    (A : Finset (CanonComp d x.t)) (F : CanonComp d x.t → ℝ)
    (hA : S ⊆ A) (hF : ∀ γ ∈ A, 0 ≤ F γ)
    (h₂ : (∑ i, (∑ γ ∈ A with i ∈ Chosen.time L₀ γ, F γ)^2) ≤
      (a₁ * (C.stop * r₁ * Real.sqrt Y₁))^2)
    (he : Direct hd Q ε h p x w η a v α G S z C F) :
    (∑ γ ∈ S, P₀ γ) ≤ χ₀ * Y₁ / 64 + G.card := by
  have hn := (D0.tube_pos hd ε h).le
  rw [four_sum hd Q ε h p x w η a v α G S z hz]
  obtain ⟨V,hV⟩ := stopColumn_exists hd Q ε h p x ht w (x.P.sdl_bareLive_of_live w hw)
    η b G hb hG
  have h₁ := column_site (stops x S z) A (Chosen.time L₀) P₀ F V ((filter_subset _ _).trans hA)
    hF hV.1 ha (mul_nonneg (mul_nonneg C.stop_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    hV.2.1 h₂ (he.1 V hV)
  have h₂ := fore_sum hd Q ε h p x w η a v α G hx ht hw (forecasts x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2.1)
    (mul_nonneg C.fore_nn hn) he.2.1
  have h₃ := mat_sum hd Q ε h p x w η a v α G hx ht hw (matrices x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2)
    (mul_nonneg C.mat_nn hn) he.2.2.1
  have h₄ := arm_sum hd Q ε h p x w η a v α G hx ht hw (scalars x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2)
    (mul_nonneg C.arm_nn (Real.sqrt_nonneg _)) hE he.2.2.2
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans
    (direct_channels hd ε h C Y₁ _ hE (Nat.cast_nonneg _) hc)

open P16K2 P16K2S P16K.P3acx

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)
local notation "H₁" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "P₂" => (selfPaid hd Q ε h p x w η a v H₁)
local notation "mk₁" => (mkComp hd Q ε h p x w)


def liveSupport (V : Finset (CanonPart d x.t)) :=
  (S.filter (fun γ => ¬ Trim.main γ)).filter (fun γ => P₂ V γ ≠ 0)

local notation "T₁" => (liveSupport hd Q ε h p x w η a v S)

include hx ht hw in
theorem dark_direct (hc : ν₀ ≤ directCap hd ε h rates) (ha : 0 < a₁)
    (hs : SampleGood hd Q ε h p x η) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (F : CanonComp d x.t → ℝ) (hF : ∀ γ ∈ S, 0 ≤ F γ)
    (h₂ : (∑ i, (∑ γ ∈ S with i ∈ Chosen.time L₀ γ, F γ)^2) ≤
      (a₁ * (rates.stop * r₁ * Real.sqrt Y₁))^2)
    (he : ∀ r : PlacedReq hd Q ε h p x w, let G := trimTargets (mk₁ r (f₀ r))
      ∀ f : CanonComp d x.t → Pick d x.t,
        (∀ γ ∈ T₁ G, PlacedRoot hd Q ε h p x w η a v α₀ G γ (f γ)) →
        Direct hd Q ε h p x w η a v α₀ G (T₁ G) f rates F) :
    ∀ r : PlacedReq hd Q ε h p x w, let G := trimTargets (mk₁ r (f₀ r))
      (∑ γ ∈ S with ¬ Trim.main γ, P₂ G γ) ≤ χ₀ * Y₁ / 64 + G.card := by
  intro r G
  have hE : 0 ≤ Y₁ := by
    have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
    exact zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
      (obstacle_ge hd ε) w η a)
  have hf : (∑ γ ∈ T₁ G, P₂ G γ) = ∑ γ ∈ S with ¬ Trim.main γ, P₂ G γ := by
    refine sum_subset (filter_subset _ _) fun γ hγ he => ?_
    exact Classical.byContradiction fun h => he (mem_filter.mpr ⟨hγ,h⟩)
  rw [← hf]
  rcases (T₁ G).eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    exact add_nonneg (div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le hE)
      (by norm_num)) (Nat.cast_nonneg _)
  have hpl : r.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map.mpr ⟨_,r.1.2,rfl⟩
  have hG := target_emission hd Q ε h p x w hx.1 hpl
    (trimTargets_sub hd Q ε h p x w r (f₀ r))
  obtain ⟨g,hg⟩ := pick_family hd Q ε h p x w η a v α₀ G hx ht hw (T₁ G) hs.1
    ((P8.dom_tube hd Q ε h).2 hv) hn (fun _ hγ => (mem_filter.mp hγ).2)
    (fun _ hγ => (mem_filter.mp (mem_filter.mp hγ).1).2)
  obtain ⟨b,_,_,hb⟩ := exists_fits hd Q ε h p x ht w (x.P.sdl_bareLive_of_live w hw) η a
  exact sum_direct hd Q ε h p x w η a v α₀ G hx ht hw (T₁ G) g b hg hb hG hE rates
    hc ha S F ((filter_subset _ _).trans (filter_subset _ _)) hF h₂ (he r g hg)
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
