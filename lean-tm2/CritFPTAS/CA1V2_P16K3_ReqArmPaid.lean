import CritFPTAS.CA1V2_P16K3_ReqDarkOrdinary
import CritFPTAS.CA1V2_P16K3_ReqDarkHomePaid
import CritFPTAS.CA1V2_P16K3_ReqArmActual
import CritFPTAS.CA1V2_P16K3_ReqRoleSupport

/-! Actual scalar roots in the active family use the same envelope
and the same incoming bound as the other selected terminals. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (ReqRole.quote hd Q ε h p x w η a v)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a v H₀)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A₀))
local notation "A₁" => (fun y : ReqRole.Atom d x.t => σ₀ * (receiverSize y : ℝ))

local notation "U₁" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "Y₁" => (scoreEOf hd Q ε h p x U₁ w η a)
local notation "D₁" => (verts G₀)
local notation "R₁" => (inbound G₀)
local notation "P₁" => (ReqFine.rates hd ε h)
local notation "B₁" => (ReqRole.Atom d x.t)
local notation "T₁" => (CanonComp d x.t)
local notation "M₁" => (fun i : ScalarPath => Mode.Coupon.M (Sigma.snd (Sigma.snd i) 0))

include hx hw hs in
private theorem arm_paid_of_paths (V : B₁ → ℝ)
    (hV : Envelope L₀ p x w W₀ Q₀ V)
    (T : Finset T₁) (z : T₁ → Pick d x.t)
    (ht : 1 ≤ x.t) (hE : 0 ≤ Y₁)
    (D : Finset B₁) (E : B₁ → B₁ → Prop) (U : Finset (D4.Inc d))
    (f : B₁ → Part d x.t)
    (hz' : ∀ γ ∈ T, OK₀ γ (z γ))
    (hj : ∀ γ ∈ T, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hn : ∀ y ∈ D, 0 ≤ removeTilt L₀ σ₀ V y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => E u y),
      removeTilt L₀ σ₀ V u * Real.exp (A₁ u) ≤ A₁ y)
    (hc : ∀ γ ∈ T, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ T, encode γ ⊆ D)
    (hr : ∀ γ ∈ T, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → E u y)
    (hA : ∀ y ∈ D, A₁ y ≤ σ₀ * (receiverSize y : ℝ))
    (hle : ∀ y ∈ D, removeTilt L₀ σ₀ V y ≤ V y)
    (he : ∀ y ∈ D, Eligible L₀ p x w W₀ (f y) y ∧ V y = Q₀ (f y) y)
    (hmem : ∀ y ∈ D, ∀ q, y.row = some q → ReqRole.core q ∈ U)
    (hU : ∀ q ∈ U, q.1.pos < x.t ∧ ReqRole.core q = q) :
    ArmBudget hd Q ε h p x w η a α₀ T z
      (D0.Req.arm hd ε h * Real.sqrt (D0.tube hd ε h)) Y₁ := by
  let R (i : ScalarPath) (γ : T₁) (u : Fin (i.1+1) → B₁) : Prop :=
    RootPath D E T γ (z γ) i.2.1 u ∧
    Fibre.Recorded L₀ x w (Function.update f (u 0) (z γ).home) i.2.2 i.2.1 u
  have hex (γ) (hγ : γ ∈ T) : ∃ i : ScalarPath,
      (∀ j, (i.2.2 j).Valid P₁) ∧ First (M₁ i) (z γ).home (z γ).row (CgZ4 hd ε) ∧
      ∃ u, R i γ u := by
    obtain ⟨k,r,C,u,hp,hv,hR,hf⟩ := arm_exists hd Q ε h p x w η a v G hx hw D E T z
      (f := f) hz' (fun y hy => (he y hy).1) hγ (hj γ hγ) (hc γ hγ) (hdm γ hγ) (hr γ hγ)
    exact ⟨⟨k,r,C⟩,hv,hf,u,hp,hR⟩
  let _ : Nonempty ScalarPath :=
    ⟨⟨0,0,fun _ => ⟨⟨ReqSeries.primary 1 0 0 0 0 0,0,0,0,0,0,.fore,none,0,0⟩,none,none,none⟩⟩⟩
  choose! mode hm using hex
  let N (i : ScalarPath) := (Fintype.piFinset (fun _ : Fin (i.1+1) => D)).filter
    (fun u => ∃ γ ∈ T, R i γ u)
  have hpath (i : ScalarPath) (γ) (hγ : γ ∈ T) (hmode : mode γ = i) :
      ∃ u ∈ N i, R i γ u := by
    have hu := hm γ hγ
    rw [hmode] at hu
    obtain ⟨u,hu⟩ := hu.2.2
    refine ⟨u,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,γ,hγ,hu⟩,hu⟩
    exact ((path_menu (D := D) (u := u) (S := T) (r := i.2.1)
      (mark := fun _ => True)).mp hu.1.2.1).1
  refine arm_paths_paid hd Q ε h p x w η a v G hx ht (x.P.sdl_bareLive_of_live w hw)
    hs T z mode (fun i => Fibre.labels (N i) U) hz' hj hE
    (fun q hq => (hU q hq).1) (fun q hq => (hU q hq).2)
    (fun γ hγ => (hm γ hγ).1) (fun γ hγ => (hm γ hγ).2.1) ?_ ?_
  · intro i _
    exact arm_samples hd Q ε h p x w η a v G hx hw D E z
      (N := N i) (F := T) (U := U) (C := i.2.2) (r := i.2.1) (f := f) hz'
      (fun u hu => (mem_filter.mp hu).2)
  intro i q J hJ hi hq H hH
  have hgr (γ) (hγ : γ ∈ J) : grades (z γ).home =
      (rootK (M₁ i), rootL (M₁ i), rootG (M₁ i)) := by
    have hf := (hm γ (hJ hγ)).2.1
    rw [hi γ hγ] at hf
    exact Prod.ext hf.degree (Prod.ext hf.cont hf.gap)
  exact arm_pinned hd Q ε h p x w η a v G hx hw D E (removeTilt L₀ σ₀ V)
    A₁ J z (N := N i) (F := T) (U := U) (C := i.2.2) (r := i.2.1)
    (f := f) (V := V) hn hl (fun γ hγ => hz' γ (hJ hγ))
    (fun γ hγ => hj γ (hJ hγ)) (fun γ hγ => hdm γ (hJ hγ))
    (fun γ hγ u hu _ => point_paid hd Q ε h p x w η a v G hx hw hs V hV
      (hz' γ (hJ hγ)) u hu)
    hA hs he hle hmem hq hgr hH hz' (fun γ hγ => hpath i γ (hJ hγ) (hi γ hγ))

include hx hw hs in
theorem arm_paid (V : ReqRole.Atom d x.t → ℝ)
    (hV : Envelope L₀ p x w W₀ Q₀ V) (hload : incoming G₀ V A₁)
    (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
    (hS : S ⊆ (A₀).filter solo) (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (ht : 1 ≤ x.t) (hE : 0 ≤ Y₁) :
    ArmBudget hd Q ε h p x w η a α₀ (scalars x S z) z
      (D0.Req.arm hd ε h * Real.sqrt (D0.tube hd ε h)) Y₁ := by
  let T := scalars x S z
  have hsub : T ⊆ S := filter_subset _ _
  have hz' (γ) (hγ : γ ∈ T) := hz γ (hsub hγ)
  have hj (γ) (hγ : γ ∈ T) : (z γ).stop = none ∧ D4.demand (z γ).row.1 :=
    (mem_filter.mp hγ).2
  have hσ := div_nonneg (D0.small_pos hd h).le (by norm_num : (0:ℝ) ≤ 65536)
  obtain ⟨hn,hl,hc,hdm,hr,hA⟩ := ordinary_data L₀ σ₀ hσ A₀ T V hV.nn hload (hsub.trans hS)
  have hle (y) (_ : y ∈ D₁) : removeTilt L₀ σ₀ V y ≤ V y :=
    div_le_self (hV.nn y) (Real.one_le_exp
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hσ) (Nat.cast_nonneg _)))
  let _ : Nonempty (Part d x.t) := ⟨(z ∅).home⟩
  choose! f he using ReqRole.representatives hd Q ε h p x w η a v H₀ hx hw Q₀ V hV
  let U := (D₁).biUnion (fun y => y.row.toFinset.image ReqRole.core)
  have hmem (y) (hy : y ∈ D₁) (q) (hrow : y.row = some q) : ReqRole.core q ∈ U := by
    exact mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ (by simp [hrow])⟩
  have hU (q) (hq : q ∈ U) : q.1.pos < x.t ∧ ReqRole.core q = q := by
    obtain ⟨y,hy,hq⟩ := mem_biUnion.mp hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨B,hB,hy⟩ := mem_biUnion.mp hy
    obtain ⟨γ,hγ,hg,_⟩ := ReqRole.block_real A₀ hB
    obtain ⟨hg',_,_,hp⟩ := ReqRole.active_data hd Q ε h p x w η a v H₀ hγ
    have hd' := ReqLand.encoded_supported hd Q ε h p x w η hx hw hg' hp
      (hg.1 hy) (show y.row = some b from Option.mem_toFinset.mp hb)
    exact ⟨hd'.pos,rfl⟩
  exact arm_paid_of_paths hd Q ε h p x w η a v G hx hw hs V hV T z ht hE D₁ R₁ U f
    hz' hj hn hl hc hdm hr hA hle he hmem hU

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
