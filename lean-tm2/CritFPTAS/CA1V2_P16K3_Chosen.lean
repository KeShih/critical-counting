import CritFPTAS.CA1V2_P16K3_Principal
import CritFPTAS.CA1V2_P16K_P2_cx_Sites

/-!
# Required components with one chosen emitter per active reader

Each realized placement is priced after summation over valid choices.
Components join across occupied sites and chosen edges. The price may
vanish on any component for which the decoration does not contribute.
A single discount is shared by all classes of the normalized paired form.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Chosen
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

/-- R5 at the canonical required component weights. -/
def unmarked (W : CanonComp d x.t → ℝ) : ℝ :=
  ∑ γ ∈ allReqComps hd Q ε h p x w η,
    if compSingles x w γ = ∅ then W γ * c₀ ^ (compSig x w γ).card else 0

/-- R2 counts the permitted marked subsets, with their actual signatures. -/
def markedAt (W : CanonComp d x.t → ℝ) (j : Fin x.t) : ℝ :=
  ∑ γ ∈ allReqComps hd Q ε h p x w η,
    ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ then
        W γ * c₀ ^ (compSig x w γ).card else 0

/-- The site price of each placement may be covered by a sum over choices of
emitters with a common global payment T. -/
def Dominates (T : ℝ) (W : CanonComp d x.t → ℝ) : Prop :=
  ∀ r : PlacedReq hd Q ε h p x w,
    Real.exp (-T) * (‖rawExact hd Q ε h p x w η a u z v θ r.1.1.2‖ *
      Real.exp (δ₀ * ((footprint' L₀ x r.1.1.2).card : ℝ))) ≤
      ∑ f ∈ validChoices hd Q ε h p x w η r,
        ∏ γ ∈ mkComp hd Q ε h p x w r f, W γ

def Budget (T : ℝ) (W : CanonComp d x.t → ℝ) : Prop :=
  2 * (T + unmarked hd Q ε h p x w η W) +
    (∑ j, Real.log (1 + markedAt hd Q ε h p x w η W j ^ 2)) ≤
      3 * ((τ₀).χ * E₀ w η a) / 2 + 2 * Real.log B₀

def Required : Prop :=
  ∃ (T : ℝ) (W : CanonComp d x.t → ℝ), 0 ≤ T ∧ (∀ γ, 0 ≤ W γ) ∧
    Dominates hd Q ε h p x u z v w η a θ T W ∧ Budget hd Q ε h p x eu w η a T W

attribute [local irreducible] reqClass' allReqComps validChoices reqCompCount reqCompVal liftToIdx

theorem markedAt_nonneg (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ) (j : Fin x.t) :
    0 ≤ markedAt hd Q ε h p x w η W j := by
  refine sum_nonneg fun γ _ => sum_nonneg fun A _ => ?_
  split_ifs
  · exact mul_nonneg (hW γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  · exact le_rfl

theorem markedAt_le (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ) (j : Fin x.t) :
    markedAt hd Q ε h p x w η W j ≤
      ∑ γ ∈ (allReqComps hd Q ε h p x w η).filter (fun γ => j ∈ compMarks x w γ),
        W γ * c₀ ^ (compSig x w γ).card *
          (2 : ℝ) ^ (compMarks x w γ \ compSingles x w γ).card := by
  have hc := (altCore.cperm_pos hd ε h).le
  rw [markedAt, Finset.sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hj : j ∈ compMarks x w γ
  · rw [if_pos hj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hW γ) (pow_nonneg hc _))
    have hsub : (univ.filter (fun A : Finset (Fin x.t) =>
        j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)).image
          (fun A => A \ compSingles x w γ) ⊆
        (compMarks x w γ \ compSingles x w γ).powerset := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hA).2.2.2 Subset.rfl)
    have hinj : Set.InjOn (fun A : Finset (Fin x.t) => A \ compSingles x w γ)
        ((univ.filter (fun A : Finset (Fin x.t) =>
          j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)) : Set (Finset (Fin x.t))) := by
      intro A₁ hA₁ A₂ hA₂ he
      dsimp only at he
      rw [← sdiff_union_of_subset (mem_filter.mp hA₁).2.2.1,
        ← sdiff_union_of_subset (mem_filter.mp hA₂).2.2.1, he]
    have hcard : (univ.filter (fun A : Finset (Fin x.t) =>
        j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ)).card ≤
        2 ^ (compMarks x w γ \ compSingles x w γ).card := by
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans_eq (card_powerset _)
    exact_mod_cast hcard
  · rw [if_neg hj]
    exact le_of_eq (sum_eq_zero fun A _ => if_neg fun hc' => hj (hc'.2.2 hc'.1))


open private altAgy.W2.sum_siteCls_eq altAgy.W2.siteCls_cls_sep altAgy.W2.siteCls_cls_sig
  altAgy.W2.siteCls_cls_allows altAgy.W2.siteCls_cls_key
  from CritFPTAS.CA1V2_P16_alt_agy_SiteGas

attribute [local irreducible] siteCls

private def scaled (T : ℝ) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (U : Finset (Site' x)) : ℂ :=
  (Real.exp (-T) : ℂ) * R₀ D k U

local notation "R₁" => (scaled hd Q ε h p x u z v w η a θ)

private theorem cost_scaled (T : ℝ) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost Z₀ (R₁ T D k) δ₀ = Real.exp (-T) * Connected.cost Z₀ (R₀ D k) δ₀ := by
  unfold scaled
  rw [DartHardCore.cost_smul Z₀ _ (optional'_empty hd Q ε h p x w η a u z v θ),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem dom (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost Z₀ (R₁ T D k) δ₀ ≤
      ∑ ρ ∈ siteCls hd Q ε h p x w η D k,
        ∏ j ∈ ρ, W (reqCompVal hd Q ε h p x w η j) := by
  rw [cost_scaled]
  refine (mul_le_mul_of_nonneg_left
    (cost_restrict'_le_placedReq hd Q ε h p x w η a u z v θ hx hw D k δ₀)
    (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum, altAgy.W2.sum_siteCls_eq hd Q ε h p x w η hx D k]
  refine sum_le_sum fun r _ => (hdm r).trans_eq ?_
  refine sum_congr rfl fun f hf => ?_
  exact (prod_liftToIdx hd Q ε h p x w η (mkComp_subset_allReqComps hd Q ε h p x w η r hf) W).symm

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
  cls := siteCls hd Q ε h p x w η
  cls_sep := fun D k _ hρ _ hj₁ _ hj₂ hne =>
    altAgy.W2.siteCls_cls_sep hd Q ε h p x w η hx D k hρ hj₁ hj₂ hne
  cls_sig := fun D k _ hρ => altAgy.W2.siteCls_cls_sig hd Q ε h p x w η hx D k hρ
  cls_allows := fun D k _ hρ J => altAgy.W2.siteCls_cls_allows hd Q ε h p x w η hx D k hρ J
  cls_key := fun D k k' _ hρ hρ' => altAgy.W2.siteCls_cls_key hd Q ε h p x w η hx D k k' hρ hρ'
  dom := dom hd Q ε h p x u z v w η a θ hx hw T W hdm

private theorem system_unmarked (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) :
    (system hd Q ε h p x u z v w η a θ hx hw T W hW hdm).unmarked c₀ =
      unmarked hd Q ε h p x w η W :=
  sum_reqCompVal_eq hd Q ε h p x w η fun γ =>
    if compSingles x w γ = ∅ then W γ * c₀ ^ (compSig x w γ).card else 0

private theorem system_markedAt (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (T : ℝ) (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) (j : Fin x.t) :
    (system hd Q ε h p x u z v w η a θ hx hw T W hW hdm).markedAt c₀ j =
      markedAt hd Q ε h p x w η W j :=
  sum_reqCompVal_eq hd Q ε h p x w η fun γ =>
    ∑ A : Finset (Fin x.t),
      if j ∈ A ∧ compSingles x w γ ⊆ A ∧ A ⊆ compMarks x w γ then
        W γ * c₀ ^ (compSig x w γ).card else 0

private theorem scaled_signed (hx : OK (L₀).K ε p x) (hw : x.P.live w) {b : ℝ}
    (hg : ∀ Y : Finset (Site' x), ‖S₀ (univ \ Y)‖ ≤
      Real.exp b * Real.exp (δ₀ * Y.card))
    (T : ℝ) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (b + T) * (Connected.cost Z₀ (R₁ T D k) δ₀ /
          Witness.wt (permBare x.P w) B₀ (KBDTol.ρ τ₀) D) := by
  rw [P16K.P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw] at hg
  have hZ := optional'_empty hd Q ε h p x w η a u z v θ
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [cost_scaled, Real.exp_add, mul_div_assoc, mul_assoc, ← mul_assoc (Real.exp T),
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, Copies.normalized, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    ← restrict'_univ hd Q ε h p x w η a u z v θ hx hw, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cost_of_delete Z₀ (R₀ D k) hZ hg) hp.le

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
  have hsb := scaled_signed hd Q ε h p x u z v w η a θ hx hw hg T D
  refine le_trans (LogPeel.paired_le_log F hd Q hB hρ (Copies.names hd Q ε h p x w) D
    (Copies.normalized hd Q ε h p x w η a u z v θ D)
    (E := b₀ + T) (l := ℓ + 1/4) (loss := (τ₀).χ * E₀ w η a)
    (fun k _ => hsb k) ?_) ?_
  · change 2 * (b₀ + T + F.unmarked c₀) +
      (∑ j, Real.log (1 + F.markedAt c₀ j ^ 2)) ≤
        2 * (ℓ + 1/4 + (τ₀).χ * E₀ w η a + Real.log B₀)
    have hU : F.unmarked c₀ = unmarked hd Q ε h p x w η W :=
      system_unmarked hd Q ε h p x u z v w η a θ hx hw T W hW hdm
    have hM : ∀ j, F.markedAt c₀ j = markedAt hd Q ε h p x w η W j :=
      system_markedAt hd Q ε h p x u z v w η a θ hx hw T W hW hdm
    simp_rw [hU, hM]
    unfold Budget at hj
    linarith only [hl,hj]
  · refine le_trans (b := Real.exp (Real.log 2 + (2 * ℓ + 2 * (τ₀).χ * E₀ w η a)))
      (Real.exp_le_exp.mpr ?_) (by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)])
    linarith only [Real.log_two_gt_d9]

end Point

/-- The three remaining tests concern only the higher-order policy, the
optional prices and the required prices. All use the same paid score. -/
theorem kbd_of_deletions (hS : ∀ w, S w ⊆ shortOrMultiOptComps hd Q ε h p x w)
    (hf : Predict.Nonneg hd Q ε h p x eu)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x eu)
    (hc : Caps hd ε h) (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SG η → ∀ a : A₀, ResidualAt hd Q ε h p x eu S u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ v θ (Y : Finset (Site' x)),
      ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
        Real.exp ((Z₁ w η a u z).re + (τ₀).χ * E₀ w η a / 8) * Real.exp (δ₀ * Y.card))
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SG η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ θ, Required hd Q ε h p x eu u z v w η a θ) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · have ht' := lt_of_not_ge ht
    have hn' := lt_of_not_ge hn
    intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨D,hD,hpolicy⟩ := quantize_good hd Q ε h p x eu S hS hf hstatic (hpaid (by omega))
      hc hx u z hu hz
      (fun hr => rest ht' hn' hr u hu' hu z hz' hz)
    apply square_of_live_charge_sampleGood hd Q ε h p x hx D hu hz hv
    intro w η a hb hmask
    rw [hD]
    refine ⟨(hpolicy η a v).1 w ⟨hb,hmask⟩, fun hw hy θ σ => ?_⟩
    refine charge_of_required hd Q ε h p x eu S u z v w η a θ hx hw _
      ((hpolicy η a v).2 w hw hmask hy)
      (gas ht' hn' w hw hmask η hy a u hu z hz v θ) ?_ σ
    exact joint ht' hn' v hv w hw hmask η hy a u hu z hz θ
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Chosen
end

/-!
# A single payment on the time sites of chosen components

Any two distinct components in the same configuration are time-disjoint
by the adjacency relation used to construct them. The placement estimate
therefore survives any nonnegative discount on the occupied sites.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Chosen
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Payments
variable {d t : ℕ}

/-- Time footprint of a canonical component. -/
def time (L : Plan d) (γ : CanonComp d t) : Finset (Fin (t+1)) :=
  γ.biUnion (fun n => Fibre.sites L n.1.core)

def discount (L : Plan d) (K : Fin (t+1) → ℝ) (W : CanonComp d t → ℝ)
    (γ : CanonComp d t) : ℝ :=
  Real.exp (-(∑ j ∈ time L γ, K j)) * W γ

theorem discount_nonneg (L : Plan d) (K : Fin (t+1) → ℝ) (W : CanonComp d t → ℝ)
    (hW : ∀ γ, 0 ≤ W γ) (γ : CanonComp d t) :
    0 ≤ discount L K W γ := mul_nonneg (Real.exp_pos _).le (hW γ)

theorem discount_le (L : Plan d) (K : Fin (t+1) → ℝ) (W : CanonComp d t → ℝ)
    (hK : ∀ j, 0 ≤ K j) (hW : ∀ γ, 0 ≤ W γ) (γ : CanonComp d t) :
    discount L K W γ ≤ W γ :=
  mul_le_of_le_one_left (hW γ)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun j _ => hK j)))

theorem discount_add (L : Plan d) (K H : Fin (t+1) → ℝ) (W : CanonComp d t → ℝ) :
    discount L H (discount L K W) = discount L (K + H) W := by
  funext γ
  simp only [discount, Pi.add_apply, sum_add_distrib, neg_add, Real.exp_add]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end Payments

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "c₀" => (altCore.cperm hd ε h)
variable (eu : Predict.Units hd Q ε h p x)
variable (u : U3) (z v : ℂ) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "C₀" => (allReqComps hd Q ε h p x w η)
local notation "E₀" => (scoreEOf hd Q ε h p x eu w η a)

theorem time_disjoint (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    ((mkComp hd Q ε h p x w r f) : Set (CanonComp d x.t)).PairwiseDisjoint (time L₀) := by
  intro γ hγ γ' hγ' hne
  change γ ∈ mkComp hd Q ε h p x w r f at hγ
  change γ' ∈ mkComp hd Q ε h p x w r f at hγ'
  unfold mkComp at hγ hγ'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hγ
  obtain ⟨j,_,rfl⟩ := mem_image.mp hγ'
  rcases eqClass_eq_or_disjoint hd Q ε h p x w r f i j with hij | hij
  · exact (hne (congrArg (fun A => A.image (mkNode hd Q ε h p x w r f)) hij)).elim
  change Disjoint (time L₀ _) (time L₀ _)
  unfold time
  refine Finset.disjoint_left.mpr fun k hk hk' => ?_
  obtain ⟨n,hn,hk₁⟩ := mem_biUnion.mp hk
  obtain ⟨n',hn',hk₂⟩ := mem_biUnion.mp hk'
  obtain ⟨i',hi',rfl⟩ := mem_image.mp hn
  obtain ⟨j',hj',rfl⟩ := mem_image.mp hn'
  unfold eqClass at hi' hj'
  have hstep : partAdj hd Q ε h p x w r f j' i' :=
    Or.inl (fun hs => Finset.disjoint_left.mp hs hk₂ hk₁)
  have hreach : partReach hd Q ε h p x w r f j i' :=
    Relation.ReflTransGen.tail (mem_filter.mp hj').2 hstep
  unfold eqClass at hij
  exact Finset.disjoint_left.mp hij hi' (mem_filter.mpr ⟨mem_univ _, hreach⟩)

theorem time_nonempty (γ : CanonComp d x.t) (hγ : γ ∈ C₀) : (time L₀ γ).Nonempty := by
  obtain ⟨r,f,_,hc⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  unfold mkComp at hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  have hi : i ∈ eqClass hd Q ε h p x w r f i :=
    by
      unfold eqClass
      exact mem_filter.mpr ⟨mem_univ _, partReach_refl hd Q ε h p x w r f i⟩
  unfold time
  obtain ⟨k,hk⟩ := sites_nonempty L₀ (mkNode hd Q ε h p x w r f i).1.core
  exact ⟨k, mem_biUnion.mpr ⟨_, mem_image_of_mem (mkNode hd Q ε h p x w r f) hi, hk⟩⟩

theorem dominates_discount (T : ℝ) (W : CanonComp d x.t → ℝ) (K : Fin (x.t+1) → ℝ)
    (hW : ∀ γ, 0 ≤ W γ) (hK : ∀ j, 0 ≤ K j)
    (hdm : Dominates hd Q ε h p x u z v w η a θ T W) :
    Dominates hd Q ε h p x u z v w η a θ (T + ∑ j, K j) (discount L₀ K W) := by
  intro r
  rw [add_comm T _, neg_add, Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hdm r) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun f _ => ?_
  exact SitePayment.pay_once _ (time L₀) W hW K hK (time_disjoint hd Q ε h p x w r f)

/-- R2 can be bounded before the additional unmarked discount. -/
theorem markedAt_mono (W V : CanonComp d x.t → ℝ) (hle : ∀ γ ∈ C₀, W γ ≤ V γ)
    (j : Fin x.t) : markedAt hd Q ε h p x w η W j ≤ markedAt hd Q ε h p x w η V j := by
  unfold markedAt
  refine sum_le_sum fun γ hγ => sum_le_sum fun A _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hle γ hγ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  · exact le_rfl

/-- Compulsory membership of j removes the factor two at a single mark. -/
theorem markedAt_le_pinned (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ) (j : Fin x.t) :
    markedAt hd Q ε h p x w η W j ≤
      ∑ γ ∈ (C₀).filter (fun γ => j ∈ compMarks x w γ),
        2 ^ ((compMarks x w γ).card - 1) * (W γ * c₀ ^ (compSig x w γ).card) := by
  rw [markedAt, Finset.sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hj : j ∈ compMarks x w γ
  · rw [if_pos hj]
    exact P4cx.marked_subsets j _ _ hj
      (mul_nonneg (hW γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _))
  · rw [if_neg hj]
    exact le_of_eq (sum_eq_zero fun A _ => if_neg fun hA => hj (hA.2.2 hA.1))

/-- Each unmarked component has a single assigned time site. -/
def unmarkedAt (W : CanonComp d x.t → ℝ) (b : CanonComp d x.t → Fin (x.t+1))
    (i : Fin (x.t+1)) : ℝ :=
  ∑ γ ∈ (C₀).filter (fun γ => b γ = i),
    if compSingles x w γ = ∅ then W γ * c₀ ^ (compSig x w γ).card else 0

theorem unmarkedAt_nonneg (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (b : CanonComp d x.t → Fin (x.t+1)) (i : Fin (x.t+1)) :
    0 ≤ unmarkedAt hd Q ε h p x w η W b i :=
  sum_nonneg fun γ _ => ite_nonneg
    (mul_nonneg (hW γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _)) le_rfl

theorem unmarked_discount_le (W : CanonComp d x.t → ℝ) (hW : ∀ γ, 0 ≤ W γ)
    (b : CanonComp d x.t → Fin (x.t+1))
    (hb : ∀ γ ∈ C₀, compSingles x w γ = ∅ → b γ ∈ time L₀ γ)
    (H : Fin (x.t+1) → ℝ) (hH : ∀ j, 0 ≤ H j) :
    unmarked hd Q ε h p x w η (discount L₀ H W) ≤
      ∑ i, Real.exp (-H i) * unmarkedAt hd Q ε h p x w η W b i := by
  refine le_trans (le_of_eq (sum_fiberwise C₀ b (fun γ =>
    if compSingles x w γ = ∅ then discount L₀ H W γ * c₀ ^ (compSig x w γ).card else 0)).symm) ?_
  refine sum_le_sum fun i _ => ?_
  rw [unmarkedAt, Finset.mul_sum]
  refine sum_le_sum fun γ hγ => ?_
  by_cases he : compSingles x w γ = ∅
  · rw [if_pos he, if_pos he, discount, mul_assoc]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
      (mul_nonneg (hW γ) (pow_nonneg (altCore.cperm_pos hd ε h).le _))
    have hi : i ∈ time L₀ γ := (mem_filter.mp hγ).2 ▸ hb γ (mem_filter.mp hγ).1 he
    exact single_le_sum (fun j _ => hH j) hi
  · rw [if_neg he, if_neg he, mul_zero]

/-- Combine the log charge for unmarked components with the marked square budget.
The original discount T may itself already contain a full set of site payments. -/
theorem required_of_log_load (T : ℝ) (W : CanonComp d x.t → ℝ) (hT : 0 ≤ T)
    (hW : ∀ γ, 0 ≤ W γ) (hdm : Dominates hd Q ε h p x u z v w η a θ T W)
    (b : CanonComp d x.t → Fin (x.t+1))
    (hb : ∀ γ ∈ C₀, compSingles x w γ = ∅ → b γ ∈ time L₀ γ)
    (A : Fin (x.t+1) → ℝ) (M : Fin x.t → ℝ)
    (hA : ∀ i, unmarkedAt hd Q ε h p x w η W b i ≤ A i)
    (hM : ∀ j, markedAt hd Q ε h p x w η W j ≤ M j)
    (hj : 2 * (T + 2 * ∑ i, Real.log (1 + A i)) +
      (∑ j, Real.log (1 + M j ^ 2)) ≤
        3 * ((τ₀).χ * E₀) / 2 + 2 * Real.log B₀) :
    Required hd Q ε h p x eu u z v w η a θ := by
  let H (i : Fin (x.t+1)) := Real.log (1 + A i)
  have hA0 (i : Fin (x.t+1)) : 0 ≤ A i :=
    (unmarkedAt_nonneg hd Q ε h p x w η W hW b i).trans (hA i)
  have hH (i : Fin (x.t+1)) : 0 ≤ H i :=
    Real.log_nonneg (le_add_of_nonneg_right (hA0 i))
  have hV := discount_nonneg L₀ H W hW
  refine ⟨T + ∑ i, H i, discount L₀ H W, add_nonneg hT (sum_nonneg fun i _ => hH i), hV,
    dominates_discount hd Q ε h p x u z v w η a θ T W H hW hH hdm, ?_⟩
  have he : unmarked hd Q ε h p x w η (discount L₀ H W) ≤ ∑ i, H i := by
    refine (unmarked_discount_le hd Q ε h p x w η W hW b hb H hH).trans ?_
    exact sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hA i) (Real.exp_pos _).le).trans (NormCX.leftover (hA0 i))
  have hm : (∑ j, Real.log (1 + markedAt hd Q ε h p x w η (discount L₀ H W) j ^ 2)) ≤
      ∑ j, Real.log (1 + M j ^ 2) := by
    refine sum_le_sum fun j _ => Real.log_le_log
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) (add_le_add le_rfl
        (pow_le_pow_left₀ (markedAt_nonneg hd Q ε h p x w η _ hV j) ?_ _))
    exact (markedAt_mono hd Q ε h p x w η _ W
      (fun γ _ => discount_le L₀ H W hH hW γ) j).trans (hM j)
  unfold Budget
  dsimp only [H] at he hm ⊢
  linarith only [he,hm,hj]

/-- The part carrying a nonempty source row contains it in its replay span. -/
theorem keep_between (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (n : CanonNode d x.t) (hn : n ∈ γ) (j : Fin x.t) (hj : partKeep n.1 j ≠ []) :
    j.val ∈ Icc n.1.core.recd.base.first n.1.core.recd.base.last := by
  obtain ⟨r,f,_,hc⟩ := (mem_allReqComps_iff hd Q ε h p x w η γ).mp hγ
  unfold mkComp at hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨k,_,rfl⟩ := mem_image.mp hn
  let I := r.1.1.2.get k
  have hc' : ReplayScale.collect I.hist.src (ReplayScale.spans L₀ p I.hist) j ≠ [] := by
    change Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L₀ p I.hist) j) ≠ [] at hj
    intro he
    rw [he] at hj
    exact hj rfl
  exact part_collect_subset_span hd Q ε h p x w (z := r.1) (List.get_mem _ k) hc'

/-- Both the free marks and the permanent signature are anchored at time sites. -/
theorem keep_time (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (n : CanonNode d x.t) (hn : n ∈ γ) (j : Fin x.t) (hj : partKeep n.1 j ≠ []) :
    j.castSucc ∈ time L₀ γ := by
  have hs := mem_Icc.mp (keep_between hd Q ε h p x w η γ hγ n hn j hj)
  have hg : 1 ≤ (L₀).block.toV1.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  unfold time
  refine mem_biUnion.mpr ⟨n,hn,?_⟩
  unfold Fibre.sites
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_⟩)
  change j.val ∈ n.1.core.recd.base.supp (L₀).block.toV1
  unfold IRec.supp IRec.pad padIv
  refine mem_union_left _ (mem_union_left _ (mem_Icc.mpr ?_))
  unfold ell0
  omega

theorem mark_time (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (j : Fin x.t) (hj : j ∈ compMarks x w γ) :
    j.rev.castSucc ∈ time L₀ γ := by
  unfold compMarks at hj
  obtain ⟨n,hn,hj'⟩ := (mem_filter.mp hj).2.2
  exact keep_time hd Q ε h p x w η γ hγ n hn j.rev hj'

theorem sig_time (γ : CanonComp d x.t) (hγ : γ ∈ C₀)
    (i : ℕ) (hi : i ∈ compSig x w γ) :
    ∃ j : Fin x.t, j.val = i ∧ j.castSucc ∈ time L₀ γ := by
  unfold compSig at hi
  have hi' := (mem_filter.mp hi).2
  split at hi'
  · rename_i ht
    obtain ⟨n,hn,hk⟩ := hi'
    exact ⟨⟨i,ht⟩, rfl, keep_time hd Q ε h p x w η γ hγ n hn ⟨i,ht⟩ hk⟩
  · exact hi'.elim
end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Chosen
end
