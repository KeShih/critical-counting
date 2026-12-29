import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Gas
import CritFPTAS.CA1V2_P16K_P2_cx_Sites
import CritFPTAS.CA1V2_P16K2_P3bDS_cx
import CritFPTAS.CA1V2_P16_Moment
import CritFPTAS.CA1V2_P16_alt_agy_EuMix

/-!
# P16K3, normalized component budgets

All real tests below are at the upper pair of radii. The optional split
uses time sites and matrix output darts, while the required components
pay for each of their time sites only once across all classes.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4096

namespace NormCX


variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "U₀" => (Predict.Units hd Q ε h p x)
local notation "I₀" => (Predict.Input hd Q ε h p x)
local notation "W₀" => (Word d x.t)

variable (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x) (u : U3) (z v : ℂ)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "ℓ₀" => (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
local notation "C₀" => (predOptComps hd Q ε h p x w)
local notation "b₀" => (cutOptW hd Q ε h p x w η a u z v θ)
local notation "P₀" => (Complex.re (∑ c ∈ C₀, b₀ c))
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "M₀" => (SitePayment.markedLoad hd Q ε h p x w η a u z v θ)
local notation "A₁" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ)


section Optional
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "S₀" => (V2CX.Markers.sys F₀ (V2CX.occupied hd Q ε h p x w))

def predictableSq : ℝ := (S₀).Qsum δ₀ R₀ C₀

def errorLog (H : Site' x → ℝ) : ℝ :=
  ∑ c ∈ univ \ C₀, Real.log (1 + Split.discounted F₀ R₀ δ₀ H c)

/-- The discounted error sum, at one fixed real pair of radii.
Neither the order nor the interpolation parameter enters this test. -/
def OptionalPrices : Prop :=
  ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
    SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a +
      (∑ i, H i) + errorLog hd Q ε h p x w η a H ≤ (τ₀).χ * E₀ / 8

theorem gas_of_prices (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (ho : OptionalPrices hd Q ε h p x f w η a) :
    Gas hd Q ε h p x f u z v w η a θ := by
  obtain ⟨H,hH,hc⟩ := ho
  intro Y
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  change ‖DartHardCore.dartPartSum univ F₀ (fun _ => (∅ : Finset PEmpty)) b₀ ∅ (univ \ Y)‖ ≤ _
  rw [Split.dart_sum F₀ (V2CX.occupied hd Q ε h p x w)]
  refine (Split.split_bound F₀ (V2CX.occupied hd Q ε h p x w) C₀ b₀ R₀ δ₀
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) H hH Y).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  rw [add_assoc P₀, add_assoc P₀]
  exact add_le_add le_rfl hc

def errorsAt (H : Site' x → ℝ) (k : CutOptComp hd Q ε h p x w → Site' x)
    (i : Site' x) : ℝ :=
  ∑ c ∈ (univ \ C₀).filter (fun c => k c = i), Split.discounted F₀ R₀ δ₀ H c

def GroupedPrices : Prop :=
  ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
    ∃ k : CutOptComp hd Q ε h p x w → Site' x, (∀ c, k c ∈ F₀ c) ∧
      SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a + (∑ i, H i) +
        ∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a H k i) ≤ (τ₀).χ * E₀ / 8

theorem gas_of_grouped (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (ho : GroupedPrices hd Q ε h p x f w η a) :
    Gas hd Q ε h p x f u z v w η a θ := by
  obtain ⟨H,hH,k,hk,hc⟩ := ho
  intro Y
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  change ‖DartHardCore.dartPartSum univ F₀ (fun _ => (∅ : Finset PEmpty)) b₀ ∅ (univ \ Y)‖ ≤ _
  rw [Split.dart_sum F₀ (V2CX.occupied hd Q ε h p x w)]
  refine (Split.split_grouped F₀ (V2CX.occupied hd Q ε h p x w) C₀ b₀ R₀ δ₀
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) H hH Y k hk).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  rw [add_assoc P₀, add_assoc P₀]
  exact add_le_add le_rfl hc

/-- Alternative to the first-power test. All nonpredictable components
are marked in the actual multiaffine gas. -/
def MarkerPrices : Prop :=
  ∃ H : Site' x → ℝ, (∀ i, 0 < H i) ∧
    (SCCube.b20C δ₀ + 1) * (S₀).Qsum δ₀
      (V2CX.Markers.price F₀ (fun c => c ∉ C₀) H R₀) univ +
        2 * ∑ i, H i ^ 2 ≤ (τ₀).χ * E₀ / 8

theorem gas_of_markers (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (ho : MarkerPrices hd Q ε h p x f w η a) :
    Gas hd Q ε h p x f u z v w η a θ := by
  obtain ⟨H,hH,hc⟩ := ho
  intro Y
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  have hb := V2CX.Markers.bound F₀ (V2CX.occupied hd Q ε h p x w)
    (fun c => c ∉ C₀) H hH b₀ R₀
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) Y
  have he : (∑ c, @ite ℂ (c ∉ C₀) (Classical.propDecidable _) 0 (b₀ c)) = ∑ c ∈ C₀, b₀ c := by
    have eq (c) : @ite ℂ (c ∉ C₀) (Classical.propDecidable _) 0 (b₀ c) =
        if c ∈ C₀ then b₀ c else 0 := by by_cases h : c ∈ C₀ <;> simp [h]
    simp only [eq, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [he, add_assoc P₀] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (add_le_add le_rfl hc)) (Real.exp_pos _).le)

end Optional

section Prediction

/-- One endpoint test on the isolated predictable terms. -/
def Issues : Prop :=
  ∑ j ∈ range (x.t + 1), radialIssue hd Q ε h p x w η a j ^ 2 ≤
    issueRate hd ε h * E₀

lemma actual_of_issues
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hi : Issues hd Q ε h p x f w η a) :
    ∑ j ∈ range (x.t + 1), issueLoad hd Q ε h p x w η a u z j ^ 2 ≤
      issueRate hd ε h * E₀ :=
  (sum_le_sum fun j _ => pow_le_pow_left₀ (issueLoad_nn hd Q ε h p x w η a u z j)
    (issue_le_radius hd Q ε h p x w η a u hu z hz j) 2).trans hi

/-- The policy is guarded on *all* good extensions even if the
nonnegative score is enlarged to account for rare stops. -/
theorem forecast_of_issues (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hm : maskBare x.P x.n x.T w ≠ 0) (hf : Predict.Nonneg hd Q ε h p x f)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hi : ∀ b, Good x b → Issues hd Q ε h p x f b η a) :
    Forecast hd Q ε h p x f (rPred hd Q ε h p x) u z v w η a θ := by
  have hnn (b : W₀) : 0 ≤ scoreEOf hd Q ε h p x f b η a :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ a => hf b a _)
      (obstacle_ge hd ε) b η a)
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
  have hvar : ∀ b, Good x b →
      variation (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x f (Score.view hd Q ε h p x η) a b := by
    intro b hb
    refine (variation_le_issues hd Q ε h p x b η a u z hx.1 v).trans
      ((actual_of_issues hd Q ε h p x f u z b η a hu hz (hi b hb)).trans ?_)
    change _ ≤ (τ₀).ξ * scoreEOf hd Q ε h p x f b η a
    refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (hnn b)
    exact div_le_self (D0.tolerance_pos hd ε h).2.2.2.1.le (by norm_num)
  unfold Forecast
  rw [P16K.P3.linear_play_eq hd Q ε h p x f _ _ _ _ _ _ hvar w hg,
    add_comm, ← sub_le_iff_le_add]
  refine (collision_le hd Q ε h p x w η a u z hx hw v θ).trans ?_
  have he := hnn w
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hg.1).2.2 _
      (scoreB26_ge _ _ _ _ (fun b _ _ a => hf b a _) (obstacle_ge hd ε) w η a)
  have hs : permBare x.P w ⊆ range (x.t + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (CA1V2J.P3.perm_bound x w j hj))
  let q := issueLoad hd Q ε h p x w η a u z
  have hs' : ∑ j ∈ permBare x.P w, q j ^ 2 ≤ issueRate hd ε h * E₀ :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _).trans
      (actual_of_issues hd Q ε h p x f u z w η a hu hz (hi w hg))
  have hd' : 0 < d := by omega
  have hc := altAgyR2.cPiB25_pos d
  have hb : issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d) ≤ ((τ₀).χ / 16) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp := (D0.tolerance_pos hd ε h).1
  refine le_trans (b := (τ₀).χ * E₀ / 16) ?_ (by
    exact div_le_div_of_nonneg_left (mul_nonneg hp.le he) (by norm_num) (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (d : ℝ) ^ 2 * ((cPiB25 d * E₀) * (issueRate hd ε h * E₀)) := by
      refine mul_le_mul_of_nonneg_left
        ((sq_sum_le_card_mul_sum_sq (s := permBare x.P w) (f := q)).trans ?_) (sq_nonneg _)
      exact mul_le_mul hπ hs' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d)) * E₀ ^ 2 := by ring
    _ ≤ ((τ₀).χ / 16) ^ 2 * E₀ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by ring

end Prediction

section RequiredPrices

local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "F₀" => (fp hd Q ε h p x w)
local notation "σ₀" => (sigC hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "T₀" => (Fin (x.t + 1))
local notation "m₀" => (marksC hd Q ε h p x w)
local notation "s₀" => (singlesC hd Q ε h p x w)
local notation "D₀" => (SitePayment.weight hd Q ε h p x w η a u z v θ)

/-- The endpoint price contains no priority colouring. -/
def mass (H : T₀ → ℝ) (γ : Γ₀) : ℝ :=
  Real.exp (-(∑ i ∈ F₀ γ.1, H i)) *
    (r₀ ^ n₀ γ * P4cx.cost hd Q ε h p x w η a v γ * c₀ ^ (σ₀ γ).card)

local notation "Q₀" => (mass hd Q ε h p x v w η a)

lemma mass_nn (H : T₀ → ℝ) (γ : Γ₀) : 0 ≤ Q₀ H γ :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) (P4cx.cost_nonneg ..))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _))

variable (H : Fin (x.t + 1) → ℝ) (b : Comp hd Q ε h p x w → Fin (x.t + 1))

def restSet : Finset Γ₀ :=
  univ.filter (fun γ : Γ₀ => ¬ (n₀ γ = 1 ∧ (σ₀ γ).Nonempty))

local notation "G₀" => (restSet hd Q ε h p x w)

/-- Exclusive choices of an unmarked component with the same charged site. -/
def unmarkedAt (i : T₀) : ℝ :=
  ∑ γ ∈ (G₀).filter (fun γ : Γ₀ => b γ = i), if s₀ γ = ∅ then Q₀ H γ else 0

def markedAt (j : Fin x.t) : ℝ :=
  ∑ γ : Γ₀, if j ∈ m₀ γ then 2 ^ ((m₀ γ).card - 1) * Q₀ H γ else 0

local notation "Y₀" => (unmarkedAt hd Q ε h p x v w η a H b)
local notation "J₀" => (markedAt hd Q ε h p x v w η a H)

lemma unmarkedAt_nn (i : T₀) : 0 ≤ Y₀ i :=
  sum_nonneg fun _ _ => ite_nonneg (mass_nn ..) le_rfl

def extra (i : T₀) : ℝ := Real.log (1 + Y₀ i)
local notation "X₀" => (extra hd Q ε h p x v w η a H b)

lemma extra_nn (i : T₀) : 0 ≤ X₀ i :=
  Real.log_nonneg (le_add_of_nonneg_right (unmarkedAt_nn ..))

/-- A paid time shared by many mutually exclusive components is
used for the logarithm and for the residual first-power sum. -/
lemma leftover {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-Real.log (1 + y)) * y ≤ Real.log (1 + y) := by
  have hpos := add_pos_of_pos_of_nonneg one_pos hy
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  rw [Real.exp_neg, Real.exp_log hpos]
  have he := inv_mul_cancel₀ hpos.ne'
  rw [mul_add, mul_one] at he
  linarith only [he,hl]

theorem mass_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (X : T₀ → ℝ) (γ : Γ₀) :
    D₀ (H + X) γ * c₀ ^ (σ₀ γ).card ≤
      Real.exp (-(∑ i ∈ F₀ γ.1, X i)) * Q₀ H γ := by
  unfold SitePayment.weight mass
  simp only [Pi.add_apply, sum_add_distrib, neg_add, Real.exp_add]
  rw [mul_comm (Real.exp _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Unmarked.strip hd Q ε h p x w η a u z v θ hx hw hu hz γ)
    (Real.exp_pos _).le) (Real.exp_pos _).le

theorem marked_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (X : T₀ → ℝ) (hX : ∀ i, 0 ≤ X i) (j : Fin x.t) :
    M₀ (H + X) j ≤ J₀ j := by
  unfold SitePayment.markedLoad markedAt
  refine sum_le_sum fun γ _ => ?_
  by_cases hj : j ∈ m₀ γ
  · rw [if_pos hj]
    have hn := mul_nonneg (SitePayment.weight_nonneg hd Q ε h p x w η a u z v θ (H + X) γ)
      (pow_nonneg (altCore.cperm_pos hd ε h).le (σ₀ γ).card)
    refine (P4cx.marked_subsets j _ _ hj hn).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (mass_le hd Q ε h p x u z v w η a θ H hx hw hu hz X γ).trans ?_
    exact mul_le_of_le_one_left (mass_nn ..)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => hX _)))
  · rw [if_neg hj]
    exact le_of_eq (sum_eq_zero fun A _ => if_neg fun hA => hj (hA.2.2 hA.1))

theorem rest_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hb : ∀ γ, b γ ∈ F₀ γ.1) :
    Packing.rest hd Q ε h p x w η a u z v θ (H + X₀) ≤ ∑ i, X₀ i := by
  refine le_trans (le_of_eq (sum_fiberwise G₀ b (fun γ =>
    if s₀ γ = ∅ then D₀ (H + X₀) γ * c₀ ^ (σ₀ γ).card else 0)).symm) ?_
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (leftover (unmarkedAt_nn hd Q ε h p x v w η a H b i))
  change _ ≤ Real.exp (-X₀ i) * Y₀ i
  rw [unmarkedAt, Finset.mul_sum]
  refine sum_le_sum fun γ hγ => ?_
  by_cases he : s₀ γ = ∅
  · rw [if_pos he, if_pos he]
    refine (mass_le hd Q ε h p x u z v w η a θ H hx hw hu hz X₀ γ).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (mass_nn ..))
    have hi : i ∈ F₀ γ.1 := (mem_filter.mp hγ).2 ▸ hb γ
    exact single_le_sum (fun j _ => extra_nn hd Q ε h p x v w η a H b j) hi
  · rw [if_neg he, if_neg he, mul_zero]

/-- Logarithmic charges for *both* loads. The quarter of the exponent
reserved for degree-one permanent placements uses the static score. -/
def JointPrices : Prop :=
  ∃ H : T₀ → ℝ, (∀ i, 0 ≤ H i) ∧ ∃ b : Γ₀ → T₀, (∀ γ, b γ ∈ F₀ γ.1) ∧
    2 * ((∑ i, H i) + 2 * ∑ i, extra hd Q ε h p x v w η a H b i) +
      (∑ j, Real.log (1 + markedAt hd Q ε h p x v w η a H j ^ 2)) ≤
        (τ₀).χ * E₀ + 2 * Real.log B₀

private lemma combine_prices {ι κ : Type} [Fintype ι] [Fintype κ]
    {K X : ι → ℝ} {M N : κ → ℝ} {c s e a r b : ℝ}
    (hs : c * s ≤ c * (2 * e)) (he : a ≤ c * s / 8 + r)
    (hr : r ≤ ∑ i, X i) (hp : ∀ j, 0 ≤ M j) (hm : ∀ j, M j ≤ N j)
    (hj : 2 * ((∑ i, K i) + 2 * ∑ i, X i) + (∑ j, Real.log (1 + N j ^ 2)) ≤
      c * e + 2 * b) :
    2 * ((∑ i, (K + X) i) + a) + (∑ j, Real.log (1 + M j ^ 2)) ≤
      3 * (c * e) / 2 + 2 * b := by
  have ht : (∑ j, Real.log (1 + M j ^ 2)) ≤ ∑ j, Real.log (1 + N j ^ 2) :=
    sum_le_sum fun j _ => Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      (add_le_add le_rfl (pow_le_pow_left₀ (hp j) (hm j) _))
  simp only [Pi.add_apply, sum_add_distrib]
  linarith only [hs, he, hr, ht, hj]

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance D0.base0 in
set_option maxHeartbeats 650000 in
theorem required_of_prices (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : P16K2.T3 hd ε h)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hs : scoreE hd Q ε h p x w η a ≤ 2 * E₀)
    (hp : JointPrices hd Q ε h p x f v w η a) :
    Required hd Q ε h p x f u z v w η a θ := by
  obtain ⟨K,hK,c,hc,hj⟩ := hp
  let X := extra hd Q ε h p x v w η a K c
  have hn : ∀ i, 0 ≤ X i := extra_nn hd Q ε h p x v w η a K c
  have hpos : ∀ i, 0 ≤ (K + X) i := fun i => add_nonneg (hK i) (hn i)
  refine ⟨K + X,hpos,?_⟩
  exact combine_prices (K := K) (X := X) (M := M₀ (K + X))
    (N := markedAt hd Q ε h p x v w η a K)
    (mul_le_mul_of_nonneg_left hs (D0.tolerance_pos hd ε h).1.le)
    (Packing.emptyLoad_le_rest hd Q ε h p x w η a u z v θ (K + X) hpos h3 hx hw hu hz)
    (rest_le hd Q ε h p x u z v w η a θ K c hx hw hu hz hc)
    (SitePayment.markedLoad_nonneg hd Q ε h p x w η a u z v θ (K + X))
    (marked_le hd Q ε h p x u z v w η a θ K hx hw hu hz X hn) hj

end RequiredPrices

section Scores

local notation "c₁" => (u7_cU hd ε h)
local notation "p₁" => (available hd ε h x)
local notation "K₁" => (D6.Grid L₀ p x)
local notation "X₁" => (D6.hidden x L₀ p)
local notation "V₁" => (Score.View hd Q ε h p x)
local notation "q₁" => (Score.view hd Q ε h p x η)
local notation "f₃" => (euStatic hd Q ε h p x)
def partition : ℝ := CritFPTAS.Z (D7.PS x).G (lamc d) (D7.PS x).S
local notation "Z₁" => (partition x)

/-- Mixing in the exponential moment retains every large score up to
an additive constant. It also retains half the sum without any loss. -/
def mix (c a b : ℝ) := Real.log ((Real.exp (c * a) + Real.exp (c * b)) / 2) / c

lemma exp_mix {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    Real.exp (c * mix c a b) = (Real.exp (c * a) + Real.exp (c * b)) / 2 := by
  rw [mix, mul_div_cancel₀ _ hc.ne', Real.exp_log (by positivity)]

lemma mix_half {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a + b ≤ 2 * mix c a b := by
  have he := convexOn_exp.2 (Set.mem_univ (c * a)) (Set.mem_univ (c * b))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at he
  have ht : 1/2 * (c * a) + 1/2 * (c * b) ≤ c * mix c a b := by
    rw [← Real.exp_le_exp, exp_mix hc]
    linarith only [he]
  apply le_of_mul_le_mul_left _ hc
  linarith only [ht]

lemma mix_right {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    b - Real.log 2 / c ≤ mix c a b := by
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sub, mul_div_cancel₀ _ hc.ne', ← Real.exp_le_exp, exp_mix hc,
    Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (by norm_num)

/-- The proposal is evaluated on the retained data and the two spins.
Its excess moment is scaled separately on each conditional fibre. -/
def enriched (g : U₀) : U₀ := fun w a q =>
  mix c₁ (f₃ w a q) (adjust hd Q ε h p x g w a q)

variable (g : Predict.Units hd Q ε h p x)
local notation "g₁" => (enriched hd Q ε h p x g)
local notation "g₂" => (adjust hd Q ε h p x g)

theorem enriched_share (q : V₁) : f₃ w a q + g₂ w a q ≤ 2 * g₁ w a q :=
  mix_half (u7_cU_pos hd ε h) _ _

theorem enriched_nn : Predict.Nonneg hd Q ε h p x g₁ := by
  intro b A q
  have hs := enriched_share hd Q ε h p x b A g q
  have hl := euStatic_nonneg hd Q ε h p x b A q
  have hr := adjust_nonneg hd Q ε h p x g b A q
  linarith only [hs,hl,hr]

theorem enriched_paid (ht : 1 ≤ x.t) : Paid hd Q ε h p x g₁ := by
  intro b hb τ A
  let μ := SCB26.jointLaw2 K₁ (D7.PS x) (X₁).toV2 τ
  have he (s : Finset x.V × Finset x.V) : μ s * Real.exp (c₁ * Predict.pay hd Q ε h p x g₁ b s τ A) =
      (μ s * Real.exp (c₁ * Predict.pay hd Q ε h p x f₃ b s τ A) +
       μ s * Real.exp (c₁ * Predict.pay hd Q ε h p x g₂ b s τ A)) / 2 := by
    unfold Predict.pay enriched
    rw [exp_mix (u7_cU_pos hd ε h), ← mul_div_assoc, mul_add]
  change ∑ s, μ s * Real.exp (c₁ * Predict.pay hd Q ε h p x g₁ b s τ A) ≤ _
  simp_rw [he]
  rw [← sum_div, sum_add_distrib]
  have ha := euStatic_paid hd Q ε h p x ht b hb τ A
  have hh := adjust_paid hd Q ε h p x g b hb τ A
  unfold μ u7_cU
  linarith only [ha,hh]

theorem static_le_enriched :
    scoreE hd Q ε h p x w η a ≤ 2 * scoreEOf hd Q ε h p x g₁ w η a := by
  refine scoreEOf_mono hd ε h Q p x (f₁ := f₃) (by norm_num : (1:ℝ) ≤ 2) ?_ w η a
  intro b A q
  exact (le_add_of_nonneg_right (adjust_nonneg hd Q ε h p x g b A q)).trans
    (enriched_share hd Q ε h p x b A g q)

theorem proposal_le_enriched (hg : Predict.Nonneg hd Q ε h p x g)
    (hp : Paid hd Q ε h p x g) (hw : (x.P.bareRun w).isSome) :
    g w a q₁ - Real.log 2 / c₁ ≤ scoreEOf hd Q ε h p x g₁ w η a := by
  rw [← adjust_view hd Q ε h p x g hg hp w hw a η]
  exact (mix_right (u7_cU_pos hd ε h) (f₃ w a q₁) (g₂ w a q₁)).trans
    (units_le_scoreEOf hd ε h Q p x g₁ w η a)

/-- Specialization to the all-vacant first spin. Even the whole row
of redraws can use this bonus (P16K3-plan §2.3). -/
def vacancyBonus : U₀ := fun b _ q =>
  if q.2.1 = ∅ then Real.log (1 + p₁ b * Z₁) / c₁ else 0

local notation "g₀" => (vacancyBonus hd Q ε h p x)

theorem vacancy_nn : Predict.Nonneg hd Q ε h p x g₀ := by
  intro b A q
  have hz : 0 < Z₁ := CritFPTAS.Z_pos (lamc_pos hd).le _
  exact ite_nonneg (div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (mul_pos (available_pos hd ε h x b) hz).le))
    (u7_cU_pos hd ε h).le) le_rfl

theorem vacancy_paid : Paid hd Q ε h p x g₀ := by
  intro b _ τ A
  let μ := SCB26.jointLaw2 K₁ (D7.PS x) (X₁).toV2 τ
  have hm := SCB26.N.jointLaw2_facts hd x.V K₁ (D7.PS x) (X₁).toV2 τ
  have hz : 0 < Z₁ := CritFPTAS.Z_pos (lamc_pos hd).le _
  have hp := available_pos hd ε h x b
  have he (s : Finset x.V × Finset x.V) : Real.exp (c₁ * Predict.pay hd Q ε h p x g₀ b s τ A) =
      1 + (if s.1 = ∅ then p₁ b * Z₁ else 0) := by
    change Real.exp (c₁ * (if s.1 = ∅ then Real.log (1 + p₁ b * Z₁) / c₁ else 0)) = _
    by_cases hv : s.1 = ∅
    · rw [if_pos hv, if_pos hv, mul_div_cancel₀ _ (u7_cU_pos hd ε h).ne',
        Real.exp_log (by positivity)]
    · simp [hv]
  have hs : ∑ s, μ s * (if s.1 = ∅ then p₁ b * Z₁ else 0) ≤ p₁ b := by
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true]
    rw [← sum_mul]
    change (∑ t, SCB26.jointLaw2 K₁ (D7.PS x) (X₁).toV2 τ (∅,t)) * _ ≤ _
    rw [hm.2.2, Hid2.spinLaw]
    split
    · unfold partition at hz ⊢
      rw [gibbsW, card_empty, pow_zero, one_div, mul_left_comm,
        inv_mul_cancel₀ hz.ne', mul_one]
    · rw [zero_mul]
      exact hp.le
  change ∑ s, μ s * Real.exp (c₁ * Predict.pay hd Q ε h p x g₀ b s τ A) ≤ _
  simp_rw [he]
  rw [spending μ _ hm.1.2]
  exact (add_le_add le_rfl hs).trans_eq (by rw [available,add_sub_cancel])

theorem vacancy_score (hw : (x.P.bareRun w).isSome) (hv : η.1 = ∅) :
    Real.log (1 + p₁ w * Z₁) / c₁ - Real.log 2 / c₁ ≤
      scoreEOf hd Q ε h p x (enriched hd Q ε h p x g₀) w η a := by
  have ht := proposal_le_enriched hd Q ε h p x w η a g₀
    (vacancy_nn hd Q ε h p x) (vacancy_paid hd Q ε h p x) hw
  rwa [vacancyBonus, if_pos (show (q₁).2.1 = ∅ from hv)] at ht

end Scores

/-! ### The actual increments at stopped links

The issuer is the departing position of D4.stopped. We take one entry
per gap and depth, independent of how many placements use the same link.
These are the realized differences, without a supremum over explicit spins.
See stops.md (U4)–(U5) and combination.md:32–46. -/

namespace Stop
open SC.Words
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "K₀" => (D6.Grid L₀ p x)

def idx (i : Fin x.t) : D6.Index d x.t :=
  .inr (i.castSucc, AH.N.RD8S.slotL (letterAt w i))

def sample (q : V₀) : Ω L₀ p x :=
  (Predict.reference hd Q ε h p x q, (P8.basePoint L₀ p x).2)

variable (q : Score.View hd Q ε h p x) (i : Fin x.t) (g j : ℕ)
local notation "y₀" => (sample hd Q ε h p x q)
local notation "I₁" => (idx x w i)
local notation "o₀" => (D6.observed x L₀ p (Prod.fst y₀))
local notation "r₁" => (D6.actual x w L₀ (D6.Draw.status o₀))

def depth : ℕ := (r₁).F.R I₁

def value (n : ℕ) : ℂ :=
  let D := D8.slot x w I₁ n
  let pins := D8.terminals x K₀ D none
  let st := D8.marks x D (pins ∪ pins) (D8.status L₀ p x w y₀ I₁)
  D8.link x K₀ D none st (o₀).spin g

local notation "R₀" => (depth hd Q ε h p x w q i)

def increment : ℂ :=
  let k := SC.KID.RowSplitKind.u4 (value hd Q ε h p x w q i g)
    (D6.cap x w L₀ r₁ I₁) (D8.first L₀ p x w y₀ I₁ g R₀ g) R₀
  if j < R₀ then k.termVal 0 (.u4E 0 j) else 0

theorem before_eq (y : Ω L₀ p x) (I : IRec2 d) (row : RowD) (hc : row.ch = .stop)
    (ht : row.term = .u4E g j) (hg : D5.stopGap I.base row.pos = g) :
    D8.before L₀ p x w y I row I₁ =
      increment hd Q ε h p x w (Score.view hd Q ε h p x y.1) i g j := by
  simp only [D8.before, hc, ht, hg, D8.atDepth, true_and]
  rfl

theorem unitBefore_eq (I : IRec2 d) (row : RowD) (hc : row.ch = .stop)
    (ht : row.term = .u4E g j) (hg : D5.stopGap I.base row.pos = g) :
    unitBefore L₀ p x w η I row I₁ = increment hd Q ε h p x w q₀ i g j := by
  simp only [unitBefore, hc, ht, hg, unitAtDepth, true_and]
  rfl

local notation "e₀" => (increment hd Q ε h p x w q i)
variable (κ α : ℝ)

def load : ℝ :=
  ∑ l ∈ Icc 1 (x.t + 1), ∑ n ∈ range R₀,
    Real.exp (κ * ((l:ℝ) + n)) * ‖e₀ l n‖ ^ 2

local notation "T₁" => (load hd Q ε h p x w q i κ)

lemma load_nn : 0 ≤ T₁ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

def price : ℝ := max 1 (α * Real.sqrt T₁)
local notation "b₁" => (price hd Q ε h p x w q i κ α)

lemma price_pos : 0 < b₁ := zero_lt_one.trans_le (le_max_left _ _)

/-- An issuer pays for its whole level sum once. -/
theorem log_price : Real.log b₁ ≤ α ^ 2 * T₁ := by
  have hn := load_nn hd Q ε h p x w q i κ
  unfold price
  rcases le_total (α * Real.sqrt T₁) 1 with hle | hle
  · rw [max_eq_left hle, Real.log_one]
    exact mul_nonneg (sq_nonneg _) hn
  · rw [max_eq_right hle]
    refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hle)).trans ?_
    rw [← Real.sq_sqrt hn, Real.sqrt_sq (Real.sqrt_nonneg _), ← mul_pow]
    exact (sub_le_self _ zero_le_one).trans (le_self_pow₀ hle (by decide))

theorem level_le (hg : 1 ≤ g ∧ g ≤ x.t + 1) :
    Real.exp (κ * ((g:ℝ) + j) / 2) * ‖e₀ g j‖ ≤ Real.sqrt T₁ := by
  by_cases hj : j < R₀
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    refine le_trans ?_ (single_le_sum
      (f := fun l : ℕ => ∑ n ∈ range R₀, Real.exp (κ * ((l:ℝ) + n)) * ‖e₀ l n‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (mem_Icc.mpr hg))
    exact single_le_sum (f := fun n : ℕ => Real.exp (κ * ((g:ℝ) + n)) * ‖e₀ g n‖ ^ 2)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_range.mpr hj)
  · have hz : e₀ g j = 0 := if_neg hj
    rw [hz, norm_zero, mul_zero]
    exact Real.sqrt_nonneg _

theorem normalized_level (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) (ν : ℝ) :
    Real.exp (ν * j) * ‖e₀ g j‖ / b₁ ≤
      Real.exp (-(κ * g / 2)) / α * Real.exp (ν - κ / 2) ^ j := by
  have hl := (mul_le_mul_of_nonneg_left
    (level_le hd Q ε h p x w q i g j κ hg) hα.le).trans (le_max_right (1:ℝ) _)
  have hb := price_pos hd Q ε h p x w q i κ α
  rw [div_le_iff₀ hb, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hα]
  have hh := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Real.exp_pos (-(κ * g / 2))).le (pow_nonneg (Real.exp_pos (ν - κ/2)).le j))
  refine le_trans (le_of_eq ?_) hh
  have he : Real.exp (ν * j) =
      Real.exp (-(κ * g / 2)) * Real.exp (ν - κ / 2) ^ j *
        Real.exp (κ * ((g:ℝ) + j) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- Explicit uniform price, including the added radius tilt, after division
by the marker at the issuer. No growth in the number of levels remains. -/
theorem normalized_gap (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    ∑ j ∈ range R₀, Real.exp (ν * j) * ‖e₀ g j‖ / b₁ ≤
      Real.exp (-(κ * g / 2)) / α / (1 - Real.exp (ν - κ / 2)) := by
  refine (sum_le_sum fun j _ => normalized_level hd Q ε h p x w q i g j κ α hα hg ν).trans ?_
  rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hν))), mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le hα.le)
    (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))

/-- A concrete proposal for the stop part of the score. -/
def proposal (β : ℝ) : U₀ := fun b _ y =>
  β * ∑ k : Fin x.t, load hd Q ε h p x b y k κ

variable (β : ℝ)
local notation "T₀" => (proposal hd Q ε h p x κ β)
local notation "f₀" => (enriched hd Q ε h p x T₀)

theorem proposal_nn (hβ : 0 ≤ β) : Predict.Nonneg hd Q ε h p x T₀ :=
  fun _ _ _ => mul_nonneg hβ (sum_nonneg fun _ _ => load_nn ..)

/-- The concrete proposal is always valid after conditional rescaling.
The U5 moment suffices to keep it undiminished before mixing. -/
theorem total_price (hw : (x.P.bareRun w).isSome) (hβ : 0 < β)
    (hp : Paid hd Q ε h p x T₀) :
    β * (∑ k : Fin x.t, Real.log (price hd Q ε h p x w q₀ k κ α)) ≤
      2 * α ^ 2 * scoreEOf hd Q ε h p x f₀ w η a := by
  have hs := enriched_share hd Q ε h p x w a T₀ q₀
  rw [adjust_view hd Q ε h p x T₀ (proposal_nn hd Q ε h p x κ β hβ.le) hp w hw a η] at hs
  have hl : T₀ w a q₀ ≤ 2 * scoreEOf hd Q ε h p x f₀ w η a :=
    (le_add_of_nonneg_left (euStatic_nonneg hd Q ε h p x w a q₀)).trans
      (hs.trans (mul_le_mul_of_nonneg_left (units_le_scoreEOf hd ε h Q p x f₀ w η a)
        (by norm_num)))
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => log_price hd Q ε h p x w q₀ k κ α) hβ.le).trans ?_
  rw [← Finset.mul_sum, mul_left_comm β]
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg α)).trans_eq (by ring)


/-- The moment from (U5), with its own constants. The realised increments
in the load suffice, so no additional maximization over spins is needed. -/
def Moment (c C : ℝ) : Prop :=
  ∀ b : W₀, (x.P.bareRun b).isSome → ∀ τ A,
    ∑ s, SCB26.jointLaw2 K₀ (D7.PS x) (D6.hidden x L₀ p).toV2 τ s *
      Real.exp (c * Predict.pay hd Q ε h p x (proposal hd Q ε h p x κ 1) b s τ A) ≤
        Real.exp (C * Probe2A5.zWord x.P (D0.path hd ε) b)

lemma paid_of_le {F G : U₀} (hp : Paid hd Q ε h p x G)
    (hm : ∀ b A y, F b A y ≤ G b A y) : Paid hd Q ε h p x F := by
  intro b hb τ A
  refine le_trans ?_ (hp b hb τ A)
  have hn := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (D6.hidden x L₀ p).toV2 τ).1.1
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hn s)
  exact mul_le_mul_of_nonneg_left (hm b A _) (u7_cU_pos hd ε h).le

theorem proposal_paid {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hm : Moment hd Q ε h p x κ c C) :
    Paid hd Q ε h p x (proposal hd Q ε h p x κ (mixCoeff hd ε h c C)) := by
  have hp := mixUnits_paid hd ε h Q p x (f₂ := proposal hd Q ε h p x κ 1)
    hc hC (vacancy_paid hd Q ε h p x)
    (fun b hb τ A => (hm b hb τ A).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Probe2A5.biasBare_nonneg x.P b)) hC)))
  refine paid_of_le hd Q ε h p x hp fun b A y => ?_
  unfold mixUnits proposal
  rw [one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (vacancy_nn hd Q ε h p x b A y))


/-- Only a moment of the logarithm of the markers is needed. In particular,
the moment on the squares is a sufficient condition. -/
def logProposal : U₀ := fun b _ y =>
  (32 / (τ₀).χ) * ∑ k : Fin x.t, Real.log (price hd Q ε h p x b y k κ α)

local notation "g₃" => (logProposal hd Q ε h p x κ α)
local notation "f₄" => (enriched hd Q ε h p x g₃)
local notation "E₄" => (scoreEOf hd Q ε h p x f₄ w η a)

lemma logProposal_nn : Predict.Nonneg hd Q ε h p x g₃ :=
  fun _ _ _ => mul_nonneg (div_nonneg (by norm_num) (D0.tolerance_pos hd ε h).1.le)
    (sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _))

theorem logProposal_paid (hβ : 32 * α ^ 2 ≤ (τ₀).χ * β)
    (hp : Paid hd Q ε h p x T₀) : Paid hd Q ε h p x g₃ := by
  have hc := (D0.tolerance_pos hd ε h).1
  have hs : 32 / (τ₀).χ * α ^ 2 ≤ β := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm β]
    exact hβ
  have hm (b : W₀) (A : A₀) (y : V₀) : g₃ b A y ≤ T₀ b A y := by
    unfold logProposal proposal
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_left (log_price hd Q ε h p x b y k κ α)
      (div_nonneg (by norm_num) hc.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (load_nn ..)
  exact paid_of_le hd Q ε h p x hp hm

lemma energy_pos : 0 < E₄ :=
  zero_lt_one.trans_le (scoreB26_ge_one _ _ _ _
    (fun b _ _ A => enriched_nn hd Q ε h p x g₃ b A _) (obstacle_ge hd ε) w η a)

local notation "C₄" => (KBDTol.χ τ₀ * E₄ / 16)

def charge (s : ℝ) : Fin (x.t + 1) → ℝ :=
  Fin.snoc (fun k : Fin x.t => Real.log (price hd Q ε h p x w q₀ k κ s)) 0

local notation "H₄" => (charge hd Q ε h p x w η κ)

lemma charge_nn (s : ℝ) (l : Fin (x.t+1)) : 0 ≤ H₄ s l := by
  refine Fin.lastCases ?_ (fun k => ?_) l
  · rw [charge, Fin.snoc_last]
  · rw [charge, Fin.snoc_castSucc]
    exact Real.log_nonneg (le_max_left _ _)

theorem charge_sum (s : ℝ) :
    ∑ l, H₄ s l = ∑ k : Fin x.t, Real.log (price hd Q ε h p x w q₀ k κ s) := by
  simp only [charge, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero]

theorem charge_le (hw : (x.P.bareRun w).isSome)
    (hp : Paid hd Q ε h p x g₃) : (∑ l, H₄ α l) ≤ C₄ := by
  have hs := enriched_share hd Q ε h p x w a g₃ q₀
  rw [adjust_view hd Q ε h p x g₃ (logProposal_nn hd Q ε h p x κ α) hp w hw a η] at hs
  have hl : g₃ w a q₀ ≤ 2 * E₄ :=
    (le_add_of_nonneg_left (euStatic_nonneg hd Q ε h p x w a q₀)).trans
      (hs.trans (mul_le_mul_of_nonneg_left (units_le_scoreEOf hd ε h Q p x f₄ w η a)
        (by norm_num)))
  rw [charge_sum]
  unfold logProposal at hl ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (D0.tolerance_pos hd ε h).1] at hl
  linarith only [hl]

/-- On a fibre for which the proposed markers cost too much, reduce the
scale to a positive affordable value. This makes the budget unconditional.
The geometric bound is then stated with the resulting scale. -/
def scale : ℝ :=
  if (∑ l, H₄ α l) ≤ C₄ then α else
    Real.sqrt (C₄ / (1 + ∑ k : Fin x.t, load hd Q ε h p x w q₀ k κ))

local notation "s₄" => (scale hd Q ε h p x w η a κ α)
local notation "D₄" => (H₄ s₄)

theorem scale_eq (hw : x.P.live w) (hp : Paid hd Q ε h p x g₃) : s₄ = α :=
  if_pos (charge_le hd Q ε h p x w η a κ α ((SC.KID.bare_path_simple x.P w).1 hw) hp)


/-- The fixed scale depends only on the model parameters and moment
constants, and works for all the words, covers and spin samples. -/
def fixedScale (c C : ℝ) := Real.sqrt ((τ₀).χ * mixCoeff hd ε h c C / 32)

theorem uniform_scale {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hm : Moment hd Q ε h p x κ c C) :
    0 < fixedScale hd ε h c C ∧
      ∀ b : W₀, x.P.live b → ∀ y A,
        scale hd Q ε h p x b y A κ (fixedScale hd ε h c C) = fixedScale hd ε h c C := by
  have ht := div_pos (mul_pos (D0.tolerance_pos hd ε h).1
    (mixCoeff_pos hd ε h hc hC)) (by norm_num : (0:ℝ) < 32)
  refine ⟨Real.sqrt_pos_of_pos ht,fun b hb y A => scale_eq hd Q ε h p x b y A κ _ hb
    (logProposal_paid hd Q ε h p x κ _ _ ?_ (proposal_paid hd Q ε h p x κ hc hC hm))⟩
  rw [fixedScale, Real.sq_sqrt ht.le, mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0)]

lemma budget_pos : 0 < C₄ :=
  div_pos (mul_pos (D0.tolerance_pos hd ε h).1
    (energy_pos hd Q ε h p x w η a κ α)) (by norm_num)

theorem scale_pos (hα : 0 < α) : 0 < s₄ := by
  unfold scale
  split
  · exact hα
  · exact Real.sqrt_pos_of_pos (div_pos (budget_pos hd Q ε h p x w η a κ α)
      (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => load_nn ..)))

theorem budget : (∑ l, D₄ l) ≤ C₄ := by
  unfold scale
  split
  · assumption
  · let V := ∑ k : Fin x.t, load hd Q ε h p x w q₀ k κ
    have hV : 0 ≤ V := sum_nonneg fun _ _ => load_nn ..
    have hv := add_pos_of_pos_of_nonneg one_pos hV
    have hc := budget_pos hd Q ε h p x w η a κ α
    rw [charge_sum]
    refine (sum_le_sum fun k _ =>
      log_price hd Q ε h p x w q₀ k κ (Real.sqrt (C₄ / (1+V)))).trans ?_
    rw [← Finset.mul_sum, Real.sq_sqrt (div_pos hc hv).le]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (div_pos hc hv).le).trans_eq (div_mul_cancel₀ C₄ hv.ne')

/-- The discount in both endpoint estimates is the reciprocal price
in the gap estimate. -/
theorem charge_gap (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    Real.exp (-(H₄ α) i.castSucc) *
      (∑ j ∈ range (depth hd Q ε h p x w q₀ i),
        Real.exp (ν * j) * ‖increment hd Q ε h p x w q₀ i g j‖) ≤
      Real.exp (-(κ * g / 2)) / α / (1 - Real.exp (ν - κ / 2)) := by
  have hh := normalized_gap hd Q ε h p x w q₀ i g κ α
    hα hg hν
  rw [← sum_div, div_eq_inv_mul] at hh
  rw [charge, Fin.snoc_castSucc, Real.exp_neg, Real.exp_log (price_pos ..)]
  exact hh

theorem discounted_gap (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    Real.exp (-D₄ i.castSucc) *
      (∑ j ∈ range (depth hd Q ε h p x w q₀ i),
        Real.exp (ν * j) * ‖increment hd Q ε h p x w q₀ i g j‖) ≤
      Real.exp (-(κ * g / 2)) / s₄ / (1 - Real.exp (ν - κ / 2)) :=
  charge_gap hd Q ε h p x w η i g κ s₄ (scale_pos hd Q ε h p x w η a κ α hα) hg hν

/-- All the time charges extend by zero on matrix output darts. -/
def extension : Site' x → ℝ := Sum.elim D₄ (fun _ => 0)

local notation "H₅" => (extension hd Q ε h p x w η a κ α)

lemma extension_nn (l : Site' x) : 0 ≤ H₅ l := by
  cases l with
  | inl k => exact charge_nn hd Q ε h p x w η κ s₄ k
  | inr _ => exact le_rfl

lemma extension_budget : (∑ l, H₅ l) ≤ C₄ := by
  simpa only [Fintype.sum_sum_type, extension, Sum.elim_inl, Sum.elim_inr, sum_const_zero,
    add_zero] using budget hd Q ε h p x w η a κ α

/-- The remaining gas budget allows extra discounts, for example for
windows or matrix changes. Only those additional charges appear here. -/
def residualGas : Prop :=
  ∃ X : Site' x → ℝ, (∀ l, 0 ≤ X l) ∧
    ∃ k : CutOptComp hd Q ε h p x w → Site' x,
    (∀ c, k c ∈ V2CX.sites hd Q ε h p x w c) ∧
    SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a + (∑ l, X l) +
      ∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a (H₅ + X) k i) ≤ C₄

theorem optional (hr : residualGas hd Q ε h p x w η a κ α) :
    GroupedPrices hd Q ε h p x f₄ w η a := by
  obtain ⟨X,hX,k,hk,hc⟩ := hr
  refine ⟨H₅ + X, fun l => add_nonneg (extension_nn hd Q ε h p x w η a κ α l) (hX l),k,hk,?_⟩
  rw [show ∑ l, (H₅ + X) l = (∑ l, H₅ l) + ∑ l, X l from sum_add_distrib]
  linarith only [hc,extension_budget hd Q ε h p x w η a κ α]

/-- The logarithmic joint estimate after paying the stop issuers.
The assignment can use any one occupied time per component. -/
def residualJoint : Prop :=
  ∃ X : Fin (x.t+1) → ℝ, (∀ l, 0 ≤ X l) ∧
    ∃ b : Comp hd Q ε h p x w → Fin (x.t+1), (∀ γ, b γ ∈ fp hd Q ε h p x w γ.1) ∧
    2 * ((∑ l, X l) + 2 * ∑ l, extra hd Q ε h p x v w η a (D₄ + X) b l) +
      (∑ j, Real.log (1 + markedAt hd Q ε h p x v w η a (D₄ + X) j ^ 2)) ≤
        7 * ((τ₀).χ * E₄) / 8 + 2 * Real.log B₀

theorem joint (hr : residualJoint hd Q ε h p x v w η a κ α) :
    JointPrices hd Q ε h p x f₄ v w η a := by
  obtain ⟨X,hX,b,hb,hc⟩ := hr
  refine ⟨D₄ + X, fun l => add_nonneg (charge_nn hd Q ε h p x w η κ s₄ l)
    (hX l), b, hb, ?_⟩
  rw [show ∑ l, (D₄ + X) l = (∑ l, D₄ l) + ∑ l, X l from sum_add_distrib]
  linarith only [hc,budget hd Q ε h p x w η a κ α]

/-! #### The correction list in the stopped menu -/
local notation "s₁" => (AH.N.RD8S.slotL (letterAt w i))
local notation "N₁" => (D4.depth x w (Fin.val i) s₁)

def inc : D4.Inc d :=
  D4.annotate i.val none {D4.vacant i.val s₁ .stop with term := .u4E g j}

local notation "c₂" => (inc x w i g)

/-- The price is for precisely the middle list of the stopped menu,
between the one static row and the one deformation. -/
theorem menu :
    ∃ e b : D4.Inc d, e.1.term = .static ∧ b.1.term = .z4 ∧
      D4.stopped L₀ x w (i.val,i.val+g) = e :: ((List.range N₁).map c₂ ++ [b]) := by
  let r := D4.vacant i.val s₁ .stop
  let ρ := Geo3.rhoN4 x.P.GS (SCB25.bareVtx x.P w) N₁ (L₀).Cm (L₀).Cp x.t i.val
  refine ⟨D4.annotate i.val none r,D4.annotate i.val none {r with term := .z4, rho := ρ},
    rfl,rfl,?_⟩
  simp only [D4.stopped, dif_pos i.isLt, Nat.add_sub_cancel_left, D4.terms, D4.vacant,
    List.map_cons, List.map_append, List.map_map]
  rfl

lemma inc_index (I : IRec2 d) : D6.index x I (c₂ j) = some I₁ := by
  change (do
    let a ← D6.atFin (x.t+1) i.val
    let b ← D6.atFin d (s₁).val
    pure (.inr (a,b)) : Option (D6.Index d x.t)) = some I₁
  rw [D6.atFin, dif_pos (Nat.lt_succ_of_lt i.isLt), D6.atFin, dif_pos (s₁).isLt]
  rfl

theorem row_eq (I : IRec2 d) (hg : D5.stopGap I.base i.val = g) (y : Ω L₀ p x) :
    D8.row L₀ p x w y I (c₂ j) v = D8.multiplier x w (c₂ j) *
      increment hd Q ε h p x w (Score.view hd Q ε h p x y.1) i g j := by
  have ht : (c₂ j).1.term ≠ .z4 := by change CTerm.u4E g j ≠ .z4; simp
  simp only [D8.row, inc_index, if_neg ht]
  exact congrArg (D8.multiplier x w (c₂ j) * ·)
    (before_eq hd Q ε h p x w i g j y I (c₂ j).1 rfl rfl hg)

theorem fixed_eq (I : IRec2 d) (hg : D5.stopGap I.base i.val = g) :
    unitFixedRow L₀ p x w hd η (I,c₂ j) = D8.multiplier x w (c₂ j) *
      increment hd Q ε h p x w q₀ i g j := by
  have ht : (c₂ j).1.term ≠ .z4 := by change CTerm.u4E g j ≠ .z4; simp
  simp only [unitFixedRow, inc_index, if_neg ht]
  exact congrArg (D8.multiplier x w (c₂ j) * ·)
    (unitBefore_eq hd Q ε h p x w η i g j I (c₂ j).1 rfl rfl hg)

/-- The radius tilt now uses RowD.kappa, including the unit offset.
The sum is over all alternatives generated by the original menu. -/
theorem menu_price_at (I : IRec2 d) (hgap : D5.stopGap I.base i.val = g)
    (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    Real.exp (-(H₄ α) i.castSucc) * (∑ j ∈ range N₁,
      Real.exp (ν * (c₂ j).1.kappa) * ‖unitFixedRow L₀ p x w hd η (I,c₂ j)‖) ≤
      (Real.exp ν * ((d : ℝ) - 1)) *
        (Real.exp (-(κ * g / 2)) / α / (1 - Real.exp (ν - κ / 2))) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ) - 1 := by linarith
  let V (j : ℕ) := Real.exp (ν * j) * ‖increment hd Q ε h p x w q₀ i g j‖
  have hv : ∑ j ∈ range N₁, V j ≤ ∑ j ∈ range (depth hd Q ε h p x w q₀ i), V j := by
    rcases le_total N₁ (depth hd Q ε h p x w q₀ i) with hN | hN
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hN)
        (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    · refine le_of_eq (sum_subset (range_mono hN) ?_).symm
      intro j _ hj
      have he : increment hd Q ε h p x w q₀ i g j = 0 := if_neg (mt mem_range.mpr hj)
      unfold V
      rw [he,norm_zero,mul_zero]
  have hK := mul_nonneg (Real.exp_pos ν).le hd0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (charge_gap hd Q ε h p x w η i g κ α hα hg hν) hK)
  rw [mul_left_comm (Real.exp ν * _)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hv hK))
    (Real.exp_pos _).le
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hκ : (c₂ j).1.kappa = 1+j := by
    change 0 + 0 + (1+j) + 0 + 0 = 1+j
    omega
  rw [fixed_eq hd Q ε h p x w η i g j I hgap, norm_mul, hκ, Nat.cast_add,
    Nat.cast_one, mul_add, mul_one, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Envelope.multiplier_norm_le hd x w (c₂ j)) (norm_nonneg _))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_
  unfold V
  ring


theorem menu_price (I : IRec2 d) (hgap : D5.stopGap I.base i.val = g)
    (hα : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    Real.exp (-D₄ i.castSucc) * (∑ j ∈ range N₁,
      Real.exp (ν * (c₂ j).1.kappa) * ‖unitFixedRow L₀ p x w hd η (I,c₂ j)‖) ≤
      (Real.exp ν * ((d : ℝ) - 1)) *
        (Real.exp (-(κ * g / 2)) / s₄ / (1 - Real.exp (ν - κ / 2))) :=
  menu_price_at hd Q ε h p x w η i g κ s₄ I hgap (scale_pos hd Q ε h p x w η a κ α hα) hg hν

def menuWeight (I : IRec2 d) (ν : ℝ) : ℝ :=
  ∑ j ∈ range N₁,
    Real.exp (ν * (c₂ j).1.kappa) * ‖unitFixedRow L₀ p x w hd η (I,c₂ j)‖

lemma menuWeight_nn (I : IRec2 d) (ν : ℝ) :
    0 ≤ menuWeight hd Q ε h p x w η i g I ν :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- Restore a whole stretch, paying the score just once. Distinct
issuers may use arbitrary different records. -/
theorem stretch_at {E : ℝ} (hE : (∑ l, H₄ α l) ≤ E)
    (A : Finset (Fin x.t)) (I : Fin x.t → IRec2 d) (G : Fin x.t → ℕ)
    (hgap : ∀ k ∈ A, D5.stopGap (I k).base k.val = G k)
    (hα : 0 < α) (hg : ∀ k ∈ A, 1 ≤ G k ∧ G k ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    ∏ k ∈ A, menuWeight hd Q ε h p x w η k (G k) (I k) ν ≤
      Real.exp E * ∏ k ∈ A,
        (Real.exp ν * ((d : ℝ) - 1)) *
          (Real.exp (-(κ * G k / 2)) / α / (1 - Real.exp (ν - κ / 2))) := by
  have hn := charge_nn hd Q ε h p x w η κ α
  have ht : ∑ k ∈ A, (H₄ α) k.castSucc ≤ E := by
    refine le_trans ?_ hE
    rw [Fin.sum_univ_castSucc]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun k _ _ => hn k.castSucc)).trans (le_add_of_nonneg_right (hn _))
  rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht))
    (prod_nonneg fun _ _ => menuWeight_nn ..)).trans ?_
  rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (menuWeight_nn ..))
    (fun k hk => menu_price_at hd Q ε h p x w η k (G k) κ α (I k)
      (hgap k hk) hα (hg k hk) hν)

theorem stretch (A : Finset (Fin x.t)) (I : Fin x.t → IRec2 d) (G : Fin x.t → ℕ)
    (hgap : ∀ k ∈ A, D5.stopGap (I k).base k.val = G k)
    (hα : 0 < α) (hg : ∀ k ∈ A, 1 ≤ G k ∧ G k ≤ x.t + 1) {ν : ℝ} (hν : ν < κ / 2) :
    ∏ k ∈ A, menuWeight hd Q ε h p x w η k (G k) (I k) ν ≤
      Real.exp C₄ * ∏ k ∈ A,
        (Real.exp ν * ((d : ℝ) - 1)) *
          (Real.exp (-(κ * G k / 2)) / s₄ / (1 - Real.exp (ν - κ / 2))) :=
  stretch_at hd Q ε h p x w η κ s₄ (budget hd Q ε h p x w η a κ α) A I G
    hgap (scale_pos hd Q ε h p x w η a κ α hα) hg hν

end Stop


section Assembly

def Free : Prop :=
  ∃ b : W₀, x.P.live b ∧ maskBare x.P x.n x.T b ≠ 0 ∧ FreeSite (L₀).block.g x b

theorem dense (hf : Predict.Nonneg hd Q ε h p x f)
    (hn : ¬ FreeSite (L₀).block.g x w) :
    OptionalPrices hd Q ε h p x f w η a ∧
      Forecast hd Q ε h p x f 0 u z v w η a θ := by
  have he (c : CutOptComp hd Q ε h p x w) : False :=
    hn (free_of_component hd Q ε h p x w c)
  have hc : C₀ = ∅ := eq_empty_of_forall_notMem fun c _ => (he c).elim
  have hu : (univ : Finset (CutOptComp hd Q ε h p x w)) = ∅ :=
    eq_empty_of_forall_notMem fun c _ => (he c).elim
  have hE : 0 ≤ E₀ :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ a => hf b a _)
      (obstacle_ge hd ε) w η a)
  have hp := div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le hE)
    (by norm_num : (0:ℝ) ≤ 8)
  constructor
  · refine ⟨0,fun _ => le_rfl,?_⟩
    simpa [predictableSq,errorLog,SCCube.PlacementSys.Qsum,
      SCCube.PlacementSys.load,hc,hu] using hp
  · have hr : play hd Q ε h p x f 0 (Score.view hd Q ε h p x η) a u z v = 0 := by
      funext l
      simp [play, Predict.guard]
    unfold Forecast
    rw [hr, linear_null, hc, sum_empty, Complex.zero_re, zero_add]
    exact hp

def IssueTest : Prop :=
  Free hd Q ε h x →
  ∀ b : W₀, Good x b → ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ a : A₀, Issues hd Q ε h p x f b η a

def GasTest : Prop :=
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      OptionalPrices hd Q ε h p x f w η a ∨ MarkerPrices hd Q ε h p x f w η a ∨
      GroupedPrices hd Q ε h p x f w η a

def JointTest : Prop :=
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀, JointPrices hd Q ε h p x f v w η a

/-- Only the price of the required components can depend on the
interpolation point. All three tests use the same proposed correction. -/
def EndpointPrices : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ∃ g : U₀,
    IssueTest hd Q ε h p x (enriched hd Q ε h p x g) ∧
    GasTest hd Q ε h p x (enriched hd Q ε h p x g) ∧
    JointTest hd Q ε h p x (enriched hd Q ε h p x g) v

theorem tests_of_prices (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hf : Predict.Nonneg hd Q ε h p x f)
    (hs : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * scoreEOf hd Q ε h p x f w η a)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hi : IssueTest hd Q ε h p x f) (ho : GasTest hd Q ε h p x f)
    (hj : JointTest hd Q ε h p x f v) :
    ∃ r : I₀, Tests hd Q ε h p x f r u z v := by
  refine ⟨if Free hd Q ε h x then rPred hd Q ε h p x else 0, ?_⟩
  intro b hb hm y hy A t
  refine ⟨?_,?_,required_of_prices hd Q ε h p x f u z v b y A t hx hb h3 hu hz
    (hs b y A) (hj b hb hm y hy A)⟩
  · have ht : OptionalPrices hd Q ε h p x f b y A ∨ MarkerPrices hd Q ε h p x f b y A ∨
        GroupedPrices hd Q ε h p x f b y A := by
      by_cases hm' : FreeSite (L₀).block.g x b
      · exact ho b hb hm hm' y hy A
      · exact Or.inl (dense hd Q ε h p x f u z v b y A t hf hm').1
    rcases ht with ht | ht | ht
    · exact gas_of_prices hd Q ε h p x f u z v b y A t hx hb hu hz ht
    · exact gas_of_markers hd Q ε h p x f u z v b y A t hx hb hu hz ht
    · exact gas_of_grouped hd Q ε h p x f u z v b y A t hx hb hu hz ht
  · split
    next hfree =>
      exact forecast_of_issues hd Q ε h p x f u z v b y A t hx hb hm hf hu hz
        (fun b' hb' => hi hfree b' hb' y hy A)
    next hfree =>
      exact (dense hd Q ε h p x f u z v b y A t hf (fun h => hfree ⟨b,hb,hm,h⟩)).2

theorem interiorTests_of_prices (hx : OK (L₀).K ε p x) (h3 : P16K2.T3 hd ε h)
    (hp : EndpointPrices hd Q ε h p x) : InteriorTests hd Q ε h p x := by
  intro ht hn hw u _ hu z _ hz v hv
  obtain ⟨g,hi,ho,hj⟩ := hp ht hn hw v hv
  have hf := enriched_nn hd Q ε h p x g
  refine ⟨enriched hd Q ε h p x g,hf,enriched_paid hd Q ε h p x g (by omega),?_⟩
  exact tests_of_prices hd Q ε h p x _ u z v hx h3 hf
    (fun w η a => static_le_enriched hd Q ε h p x w η a g) hu hz hi ho hj

end Assembly

namespace Stop

variable (κ α : ℝ)

/-- These two residual sums use the same scale as discounted_gap.
In particular, the scale is fixed across the whole interpolation tube. -/
def GasRemainder : Prop :=
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
      ∀ a : A₀, residualGas hd Q ε h p x w η a κ α

def JointRemainder : Prop :=
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
      ∀ a : A₀, residualJoint hd Q ε h p x v w η a κ α

/-- A choice of stop score at the level of the instance, with no
dependence on the polydisk, interpolation point or priority order. -/
def Estimates : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : W₀, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∃ κ α : ℝ, IssueTest hd Q ε h p x (enriched hd Q ε h p x
    (logProposal hd Q ε h p x κ α)) ∧ GasRemainder hd Q ε h p x κ α ∧
      JointRemainder hd Q ε h p x κ α

theorem endpoint (he : Estimates hd Q ε h p x) : EndpointPrices hd Q ε h p x := by
  intro ht hn hm v hv
  obtain ⟨κ,α,hi,ho,hj⟩ := he ht hn hm
  refine ⟨logProposal hd Q ε h p x κ α, hi, ?_, ?_⟩
  · intro b hb hmask hfree y hy A
    exact Or.inr (Or.inr (optional hd Q ε h p x b y A κ α (ho b hb hmask hfree y hy A)))
  · intro b hb hmask y hy A
    exact joint hd Q ε h p x v b y A κ α (hj v hv b hb hmask y hy A)

end Stop
end NormCX

/-- The three endpoint estimates suffice for the corrected interior. -/
theorem normCoreInterior_of_prices_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (h3 : P16K2.T3 hd ε h) (hp : NormCX.EndpointPrices hd Q ε h p x) :
    NormCoreInterior hd Q ε h p x :=
  NormCX.normCore_of_tests hd Q ε h p x hx
    (NormCX.interiorTests_of_prices hd Q ε h p x hx h3 hp)


/-- Conditional assembly with the concrete D8 stop score and its
calibrated prices. The only remaining estimates are on real endpoint
sums and the tube required by the marked components. -/
theorem normCoreInterior_of_stops_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (h3 : P16K2.T3 hd ε h) (he : NormCX.Stop.Estimates hd Q ε h p x) :
    NormCoreInterior hd Q ε h p x :=
  normCoreInterior_of_prices_cx hd Q ε h p x hx h3
    (NormCX.Stop.endpoint hd Q ε h p x he)

end CritFPTAS.CA1V2J.P16.P16K3
end
