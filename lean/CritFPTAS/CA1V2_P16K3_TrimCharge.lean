import CritFPTAS.CA1V2_P16K3_TrimClass

/-! The class inequality absorbs all purely directional components
at once. Its cost is measured before the two-copy comparison. -/


noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
variable (eu : Predict.Units hd Q ε h p x)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => (scoreEOf hd Q ε h p x eu)
local notation "SG" => (SampleGood hd Q ε h p x)

variable (S : ∀ w : Word d x.t, Finset (CutOptComp hd Q ε h p x w))
local notation "Z₁" => (Mixed.selected hd Q ε h p x S)
local notation "c₀" => (altCore.cperm hd ε h)

section Point
variable (u : U3) (z v : ℂ) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "S₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "b₀" => (Complex.re (Z₁ w η a u z) + KBDTol.χ τ₀ * E₀ w η a / 8)

local notation "Z₀" => (optional' hd Q ε h p x w η a u z v θ)
local notation "R₀" => (restrict' hd Q ε h p x w η a u z v θ)


open private Chosen.scaled Chosen.cost_scaled Chosen.scaled_signed
  from CritFPTAS.CA1V2_P16K3_Chosen
local notation "R₁" => (Chosen.scaled hd Q ε h p x u z v w η a θ)
local notation "C₀" => (allReqComps hd Q ε h p x w η)
local notation "V₀" => (reqCompVal hd Q ε h p x w η)
attribute [local irreducible] reqClass' allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

def Dominates (T : ℝ) (W : CanonComp d x.t → ℝ) : Prop :=
  ∀ (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t),
    Real.exp (-T) * (∑ r ∈ reqClass' hd Q ε h p x w D k,
      ‖rawExact hd Q ε h p x w η a u z v θ r.1.1.2‖ *
        Real.exp (δ₀ * ((footprint' L₀ x r.1.1.2).card : ℝ))) ≤
      ∑ ρ ∈ classes hd Q ε h p x w η D k, ∏ j ∈ ρ, W (V₀ j)

def Required : Prop :=
  ∃ (T : ℝ) (W : CanonComp d x.t → ℝ), 0 ≤ T ∧ (∀ γ, 0 ≤ W γ) ∧
    Dominates hd Q ε h p x u z v w η a θ T W ∧ Chosen.Budget hd Q ε h p x eu w η a T W


private theorem dom (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost Z₀ (R₁ T D k) δ₀ ≤
      ∑ ρ ∈ classes hd Q ε h p x w η D k,
        ∏ j ∈ ρ, W (reqCompVal hd Q ε h p x w η j) := by
  rw [Chosen.cost_scaled]
  refine (mul_le_mul_of_nonneg_left
    (cost_restrict'_le_placedReq hd Q ε h p x w η a u z v θ hx hw D k δ₀)
    (Real.exp_pos _).le).trans (hdm D k)

private def system (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) :
    altCore.FineSys x.P w Z₀ (R₁ T) δ₀ where
  Γ := Fin (reqCompCount hd Q ε h p x w η)
  fin := inferInstance
  deq := inferInstance
  marks := fun j => compMarks x w (reqCompVal hd Q ε h p x w η j)
  singles := fun j => compSingles x w (reqCompVal hd Q ε h p x w η j)
  sig := fun j => compSig x w (reqCompVal hd Q ε h p x w η j)
  W := fun j => W (reqCompVal hd Q ε h p x w η j)
  W_nonneg := fun j => hW (reqCompVal hd Q ε h p x w η j)
  singles_sub := fun j => compSingles_sub x w (reqCompVal hd Q ε h p x w η j)
  cls := classes hd Q ε h p x w η
  cls_sep := fun D k _ hρ _ hj₁ _ hj₂ hne =>
    classes_cls_sep hd Q ε h p x w η hx D k hρ hj₁ hj₂ hne
  cls_sig := fun D k _ hρ => classes_cls_sig hd Q ε h p x w η hx D k hρ
  cls_allows := fun D k _ hρ J => classes_cls_allows hd Q ε h p x w η hx D k hρ J
  cls_key := fun D k k' _ hρ hρ' => classes_cls_key hd Q ε h p x w η hx D k k' hρ hρ'
  dom := dom hd Q ε h p x u z v w η a θ hx hw T W hdm

private theorem system_unmarked (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) :
    (system hd Q ε h p x u z v w η a θ hx hw T W hW hdm).unmarked c₀ =
      Chosen.unmarked hd Q ε h p x w η W :=
  sum_reqCompVal_eq hd Q ε h p x w η fun γ =>
    if compSingles x w γ = ∅ then W γ * c₀ ^ (compSig x w γ).card else 0

private theorem system_markedAt (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) (j : Fin x.t) :
    (system hd Q ε h p x u z v w η a θ hx hw T W hW hdm).markedAt c₀ j =
      Chosen.markedAt hd Q ε h p x w η W j :=
  sum_reqCompVal_eq hd Q ε h p x w η fun γ =>
    ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ then
        W γ * c₀ ^ (compSig x w γ).card else 0


/-- Pairing of the normalized classes pays the quantization cost out of
the factor two in the live charge estimate. -/
theorem charge_of_required (hx : OK (L₀).K ε p x)
    (hw : x.P.live w)
    (ℓ : ℝ) (hl : (Z₁ w η a u z).re ≤ ℓ + (τ₀).χ * E₀ w η a / 8 + 1/4)
    (hg : ∀ Y : Finset (Site' x), ‖S₀ (univ \ Y)‖ ≤
      Real.exp b₀ * Real.exp (δ₀ * Y.card))
    (hr : Required hd Q ε h p x eu u z v w η a θ) (D : Witness.Sig (permBare x.P w)) :
    Copies.charge hd Q ε h p x w η a u z v θ D ≤
      2 * Real.exp (2 * ℓ + 2 * (τ₀).χ * E₀ w η a) := by
  obtain ⟨T,W,_,hW,hdm,hj⟩ := hr
  let F := system hd Q ε h p x u z v w η a θ hx hw T W hW hdm
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hsb := Chosen.scaled_signed hd Q ε h p x u z v w η a θ hx hw hg T D
  refine le_trans (LogPeel.paired_le_log F hd Q hB hρ (Copies.names hd Q ε h p x w) D
    (Copies.normalized hd Q ε h p x w η a u z v θ D)
    (E := b₀ + T) (l := ℓ + 1/4) (loss := (τ₀).χ * E₀ w η a)
    (fun k _ => hsb k) ?_) ?_
  · change 2 * (b₀ + T + F.unmarked c₀) +
      (∑ j, Real.log (1 + F.markedAt c₀ j ^ 2)) ≤
        2 * (ℓ + 1/4 + (τ₀).χ * E₀ w η a + Real.log B₀)
    have hU : F.unmarked c₀ = Chosen.unmarked hd Q ε h p x w η W :=
      system_unmarked hd Q ε h p x u z v w η a θ hx hw T W hW hdm
    have hM : ∀ j, F.markedAt c₀ j = Chosen.markedAt hd Q ε h p x w η W j :=
      system_markedAt hd Q ε h p x u z v w η a θ hx hw T W hW hdm
    simp_rw [hU, hM]
    unfold Chosen.Budget at hj
    linarith only [hl,hj]
  · refine le_trans (b := Real.exp (Real.log 2 + (2 * ℓ + 2 * (τ₀).χ * E₀ w η a)))
      (Real.exp_le_exp.mpr ?_) (by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)])
    linarith only [Real.log_two_gt_d9]

end Point

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
