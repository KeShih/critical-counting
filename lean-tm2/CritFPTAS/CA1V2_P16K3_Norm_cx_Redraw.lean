import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Budget
import CritFPTAS.CA1V2_P16K3_Norm_cx_Support

/-!
# Removing the null redraws from the component estimates

The test in NormCore quantifies over arbitrary redraws. At a fixed
interpolation point the finite lists of placements have a uniform
bound over the entire hidden sample space. Thus on redraws of zero
conditional weight the score can be extended to pay the unsimplified
lists at that point. The construction leaves the policy, including
its guard on every prefix, unchanged at every legal view.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Redraw
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx D7 Stop
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 4096

private def bounded {α : Type} (f : α → ℝ) : Prop :=
  ∃ b, 0 ≤ b ∧ ∀ y, f y ≤ b

section Finite
variable {α ι : Type} {f g : α → ℝ}

private theorem bounded.add (hf : bounded f) (hg : bounded g) :
    bounded (fun y => f y + g y) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  exact ⟨a+b,add_nonneg ha hb,fun y => add_le_add (fa y) (gb y)⟩

private theorem bounded.sum (s : Finset ι) (F : α → ι → ℝ)
    (hF : ∀ i, bounded (fun y => F y i)) :
    bounded (fun y => ∑ i ∈ s, F y i) := by
  unfold bounded at hF
  choose b hb h using hF
  exact ⟨∑ i ∈ s, b i,sum_nonneg fun i _ => hb i,fun y => sum_le_sum fun i _ => h i y⟩

private theorem bounded.sel (hf : bounded f) (c : Prop) [Decidable c] :
    bounded (fun y => if c then f y else 0) := by
  obtain ⟨a,ha,fa⟩ := hf
  refine ⟨a,ha,fun y => ?_⟩
  split
  · exact fa y
  · exact ha

private theorem bounded.logSq (hf : bounded f) (hn : ∀ y, 0 ≤ f y) :
    bounded (fun y => Real.log (1 + f y ^ 2)) := by
  obtain ⟨a,_,ha⟩ := hf
  exact ⟨a^2,sq_nonneg _,fun y =>
    (Budget.log_le (sq_nonneg _)).trans (pow_le_pow_left₀ (hn y) (ha y) 2)⟩
end Finite

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (u : U3) (z v : ℂ) (w : Word d x.t) (a : D7.Cover (plan hd Q ε h) p x)
  (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "I₀" => (Fin (List.length C₀))
local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "χ₀" => (KBDTol.χ τ₀)
local notation "δ₀" => (δK hd ε h)
local notation "W₀" => (Fibre.raw hd Q ε h p x w)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "s₀" => (sigC hd Q ε h p x w)

/-- The arbitrary-point version of P3acx.raw_bounded. In particular
the shortening variable is evaluated in P7.Regularity.row_bound. -/
theorem raw_bm (i : I₀) :
    P8.BM (fun η => W₀ η a u z v θ i) := by
  have hb : P8.BM (fun η => P16.core hd Q ε h p x η a u z v w i) := by
    apply direct_bm
    refine P8.BM.listProd _ (F := fun I y => ReplayScale.stripped L₀ p x w y I u z v)
      fun I => ?_
    have hr : P8.BM (fun y => D9.replay L₀ p x w y false I) :=
      P8.BM.of_fintype (fun s => D9.replay L₀ p x w
        ((s, (P8.basePoint L₀ p x).1.2), (P8.basePoint L₀ p x).2) false I)
        (show Measurable (fun y : Ω L₀ p x => y.1.1) from measurable_fst.fst)
    unfold ReplayScale.stripped
    exact (P8.BM.const _).mul (((hr.mul (P8.cover L₀ p x w I)).mul
      (P8.bounded_emit L₀ p x w I)).mul (P8.BM.listProd _
        (F := fun q y => D8.row L₀ p x w y I.recd q v) fun q =>
          P7.Regularity.row_bound p x w hd Q ε h I.recd q v))
  exact hb.mul (P8.BM.const _)

/-- Subtract the constant term before taking absolute values. -/
def gasCap (η : H₀) : ℝ :=
  ∑ i ∈ univ.filter (fun i : I₀ => (C₀).get i ≠ []), ‖W₀ η a u z v θ i‖

def bill (η : H₀) : ℝ :=
  gasCap hd Q ε h p x u z v w a θ η +
    SitePayment.emptyLoad hd Q ε h p x w η a u z v θ 0 +
    ∑ j, Real.log (1 + SitePayment.markedLoad hd Q ε h p x w η a u z v θ 0 j ^ 2)

private lemma item_bound (γ : Γ₀) :
    bounded (fun η => SitePayment.weight hd Q ε h p x w η a u z v θ 0 γ *
      c₀ ^ (s₀ γ).card) := by
  obtain ⟨b,hb,hb'⟩ := (raw_bm hd Q ε h p x u z v w a θ γ.1).2
  let t := Real.exp (δ₀ * (fpS hd Q ε h p x w γ.1).card)
  have ht : 0 < t := Real.exp_pos _
  have hc := altCore.cperm_pos hd ε h
  refine ⟨b*t*c₀^(s₀ γ).card, by positivity,fun η => ?_⟩
  simp only [SitePayment.weight,Pi.zero_apply,sum_const_zero,neg_zero,Real.exp_zero,one_mul,WCS]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb' η) ht.le) (by positivity)

private theorem bill_bounded : bounded (bill hd Q ε h p x u z v w a θ) := by
  unfold bill
  have hh := item_bound hd Q ε h p x u z v w a θ
  refine bounded.add (bounded.add ?_ ?_) ?_
  · unfold gasCap
    exact bounded.sum _ _ (fun i => (raw_bm hd Q ε h p x u z v w a θ i).2)
  · unfold SitePayment.emptyLoad
    exact bounded.sum _ _ (fun c => (hh c).sel _)
  refine bounded.sum _ _ fun j => bounded.logSq ?_ (fun η => SitePayment.markedLoad_nonneg ..)
  unfold SitePayment.markedLoad
  exact bounded.sum _ _ fun c => bounded.sum _ _ fun _ => (hh c).sel _

/-- There are only finitely many orders, and the bound for each is
uniform over continuous parameters of the hidden sample. -/
theorem reserve_exists : ∃ B : Word d x.t → A₀ → ℝ,
    (∀ b A, 0 ≤ B b A) ∧ ∀ b A t y, bill hd Q ε h p x u z v b A t y ≤ χ₀ * B b A := by
  have he (b : Word d x.t) (A : A₀) (t : Fin x.t → Fin m) :=
    bill_bounded hd Q ε h p x u z v b A t
  unfold bounded at he
  choose r hr hle using he
  have hχ := (D0.tolerance_pos hd ε h).1
  refine ⟨fun b A => (∑ t, r b A t) / χ₀,fun b A =>
    div_nonneg (sum_nonneg fun t _ => hr b A t) hχ.le,?_⟩
  intro b A t y
  rw [mul_div_cancel₀ _ hχ.ne']
  exact (hle b A t y).trans (single_le_sum (f := r b A) (fun i _ => hr b A i) (mem_univ _))

variable (η : D6.Sample (plan hd Q ε h) p x)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "G₀" => (gasCap hd Q ε h p x u z v w a θ η)

theorem delete (hx : OK (L₀).K ε p x) (hw : x.P.live w) (Y : Finset (Site' x)) :
    ‖Z₀ (univ \ Y)‖ ≤ Real.exp G₀ * Real.exp (δ₀ * Y.card) := by
  let S (U : Finset (Site' x)) := univ.filter fun i : I₀ =>
    isOpt L₀ p x ((C₀).get i) ∧ fpS hd Q ε h p x w i ⊆ U
  have hsub : S ∅ ⊆ S (univ \ Y) := by
    intro i hi
    obtain ⟨hi,hopt,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hopt,hf.trans (empty_subset _)⟩
  have hn : S (univ \ Y) \ S ∅ ⊆ univ.filter (fun i : I₀ => (C₀).get i ≠ []) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hopt,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hi,fun he => hb (mem_filter.mpr
      ⟨hi,hopt,(footprint'_subset_empty_iff L₀ x _).mpr he⟩)⟩
  have hz : ∑ i ∈ S ∅, W₀ η a u z v θ i = 1 := optionalS_empty hd Q ε h p x w η a u z v θ hx hw
  change ‖∑ i ∈ S (univ \ Y), W₀ η a u z v θ i‖ ≤ _
  rw [← sum_sdiff hsub,hz]
  refine (norm_add_le _ _).trans (le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))))
  rw [norm_one]
  exact (add_le_add_left ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => norm_nonneg _)) 1).trans
    (Real.add_one_le_exp _)

variable (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x)
  (B : Word d x.t → D7.Cover (plan hd Q ε h) p x → ℝ)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "P₀" => (D7.PS x)
local notation "L₁" => (legal hd Q ε h p x)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "ℓ₀" => (linear (play hd Q ε h p x f r q₀ a u z v) w)
local notation "e₀" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ 0)
local notation "m₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ 0)
local notation "J₀" => (∑ j, Real.log (1 + m₀ j ^ 2))

theorem norm_of_bill (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (hw : x.P.live w)
    (hm : maskBare x.P x.n x.T w ≠ 0) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hbill : bill hd Q ε h p x u z v w a θ η ≤ χ₀ * E₀) (hl : ℓ₀ = 0) :
    NormAt hd Q ε h p x f r u z v w η a θ := by
  let H : Fin (x.t + 1) → ℝ := 0
  let S := SitePayment.system hd Q ε h p x w η a u z v θ H (fun _ => le_rfl)
    hx ht hn hw hm hy
  refine ⟨Site' x, inferInstance, inferInstance, Z₀,
    SitePayment.scaled hd Q ε h p x w η a u z v θ H,
    δ₀, G₀ + ∑ i, H i, S, signed_of_delete hd Q ε h p x u z v w η a θ hx hw
      (delete hd Q ε h p x u z v w a θ η hx hw) H, ?_⟩
  change 2 * (G₀ + (∑ i, H i) + e₀) + J₀ ≤
    2 * (ℓ₀ + χ₀ * E₀ + Real.log (D0.base0 hd ε h))
  rw [hl,show (∑ i, H i) = 0 from sum_const_zero]
  have hj : 0 ≤ J₀ := sum_nonneg fun j _ =>
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  unfold bill at hbill
  linarith only [hbill,hj,Real.log_nonneg (D0.base0_ge hd ε h)]

def extend : Predict.Units hd Q ε h p x :=
  fun b A q => if L₁ q then f b A q else B b A

def policy : Predict.Input hd Q ε h p x :=
  fun q => if L₁ q then r q else 0

local notation "f₁" => (extend hd Q ε h p x f B)
local notation "r₁" => (policy hd Q ε h p x r)

theorem extend_nn (hf : Predict.Nonneg hd Q ε h p x f) (hb : ∀ b A, 0 ≤ B b A) :
    Predict.Nonneg hd Q ε h p x f₁ :=
  fun b A q => ite_nonneg (hf b A q) (hb b A)

theorem extend_paid (hf : Paid hd Q ε h p x f) : Paid hd Q ε h p x f₁ := by
  intro b hw τ A
  refine Eq.trans_le (sum_congr rfl ?_) (hf b hw τ A)
  intro σ _
  let q : V₀ := (ConcreteD.datOf P₀ K₀ (X₀).toV2 τ, σ)
  by_cases hl : L₁ q
  · unfold Predict.pay extend
    rw [if_pos hl]
  have hz : SCB26.jointLaw2 K₀ P₀ (X₀).toV2 τ σ = 0 := by
    unfold SCB26.jointLaw2 Hid2.redrawK
    rw [D7.indepSets_PS]
    split
    next he => exact (hl he).elim
    exact mul_zero _
  rw [hz,zero_mul,zero_mul]

/-- The guard tests all continuations at a fixed view. -/
theorem play_eq (hl : L₁ q₀) :
    play hd Q ε h p x f₁ r₁ q₀ a u z v = play hd Q ε h p x f r q₀ a u z v := by
  have he : allowance hd Q ε h p x f₁ q₀ a = allowance hd Q ε h p x f q₀ a := by
    funext b
    unfold allowance extend
    rw [if_pos hl]
  unfold play policy
  rw [if_pos hl,he]

theorem play_null (hl : ¬ L₁ q₀) : linear (play hd Q ε h p x f₁ r₁ q₀ a u z v) w = 0 := by
  have hp : play hd Q ε h p x f₁ r₁ q₀ a u z v = 0 := by
    unfold play policy
    rw [if_neg hl]
    funext l
    simp [Predict.guard]
  rw [hp,linear_null]

lemma score_eq (hl : L₁ q₀) : scoreEOf hd Q ε h p x f₁ w η a = E₀ := by
  unfold scoreEOf SCB25.scoreB26 Predict.pay extend
  split
  · rfl
  · next he => exact (he hl).elim

theorem preserve (hl : L₁ q₀) (hc : NormAt hd Q ε h p x f r u z v w η a θ) :
    NormAt hd Q ε h p x f₁ r₁ u z v w η a θ := by
  obtain ⟨ι,hι,hdι,Z,R,δ,E,S,hb,hj⟩ := hc
  refine ⟨ι,hι,hdι,Z,R,δ,E,S,hb,?_⟩
  rw [play_eq hd Q ε h p x u z v a η f r B hl]
  change _ ≤ 2 * (ℓ₀ + χ₀ * scoreEOf hd Q ε h p x f₁ w η a + _)
  rw [score_eq hd Q ε h p x w a η f B hl]
  exact hj

/-- The statement retains all status tables. Only the two redraw
conditions are added, both read from the existing score view. -/
def LegalCore : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : H₀, y.1 ∈ indepSets x.P.G x.P.S → L₁ (Score.view hd Q ε h p x y) →
    ∀ A t, NormAt hd Q ε h p x f r u z v b y A t

theorem extend_core (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (hf : Predict.Nonneg hd Q ε h p x f)
    (hp : Paid hd Q ε h p x f) (hc : LegalCore hd Q ε h p x u z v f r) :
    ∃ g : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x g ∧
      Paid hd Q ε h p x g ∧ ∃ s, NormCore hd Q ε h p x g s u z v := by
  obtain ⟨b,hb,hh⟩ := reserve_exists hd Q ε h p x u z v
  refine ⟨extend hd Q ε h p x f b,extend_nn hd Q ε h p x f b hf hb,
    extend_paid hd Q ε h p x f b hp,r₁,?_⟩
  intro w hw hm y hy A t
  by_cases hl : L₁ (Score.view hd Q ε h p x y)
  · exact preserve hd Q ε h p x u z v w A t y f r b hl (hc w hw hm y hy hl A t)
  refine norm_of_bill hd Q ε h p x u z v w A t y _ _ hx ht hn hw hm hy ?_
    (play_null hd Q ε h p x u z v w A y f r b hl)
  have hle := units_le_scoreEOf hd ε h Q p x (extend hd Q ε h p x f b) w y A
  refine (hh w A t y).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hle)
    (D0.tolerance_pos hd ε h).1.le)
  unfold extend
  rw [if_neg hl]

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Redraw
end
