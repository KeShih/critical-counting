import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P3a_cx_Forecast
import CritFPTAS.CA1V2_P16K_P3a_cx_Packing
import CritFPTAS.CA1V2_P16K_P3a_cx_Necessary
import CritFPTAS.CA1V2_P16K_P3a_cx_Rivals
import CritFPTAS.CA1V2_P16K_P3a_cx_Aggregate

/-!
# P16K.P3a at the installed radius

The conditional assembly `p3a_proof_cx` uses `RadiusIssues`, `RadiusBudget`
and `SlotOffers`. For a version with real inequalities on individual
components and explicit predictable coefficients see `p3a_of_price`.
`p3a_of_time_square` covers a separate regime without any predictor
estimate. The imported necessary tests concern the original P3a,
independently of these sufficient conditions.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace P3acx
open altAgy altAgy.DartHardCore altOpusPI

/-! ## One real comparison at the installed radii -/

lemma exponent_le_contested {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
    [DecidableEq Ω] (P : Finset Ω) (F : Ω → Finset ι) (hf : ∀ γ ∈ P, (F γ).Nonempty)
    (Q : Ω → Finset D) (r : Ω → ℝ) (δ : ℝ) (w : Ω → ℂ)
    (hw : ∀ γ ∈ P, ‖w γ‖ ≤ r γ) (hδ : 0 < δ) :
    Connected.exponent (mkDartGas P F hf Q w).Z δ ≤
      (∑ γ ∈ P, w γ).re + excess P F hf (contested F Q) r δ +
        SCCube.b20C δ * ∑ i, site P F hf (contested F Q) r δ i ^ 2 := by
  change Connected.exponent (dartPartSum P F Q w ∅) δ ≤ _
  rw [← prune F Q]
  exact exponent_le_charge P F hf (contested F Q) r δ w hw hδ

section Radius
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "τ₀" => (D0.tube hd ε h)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "Q₀" => (contested F₀ (cutOptQ hd Q ε h p x w))
local notation "W₀" => (cutOptW hd Q ε h p x w η a)

private lemma order_pos (Q : Quadrature d m) : 0 < m := by
  by_contra! hm
  have hm' : m = 0 := by omega
  subst m
  have h0 := Q.exact 0 (Nat.zero_le _)
  simp at h0

def firstOrder (Q : Quadrature d m) (t : ℕ) : Fin t → Fin m := fun _ => ⟨0, order_pos Q⟩

/-- There is no order variable in the comparison gas. -/
def atRadius (γ : Γ) : ℝ :=
  τ₀ ^ degTotal (D8.uGrade γ.1.1.2) * Real.exp (L₀).K.ν ^ D8.zGrade γ.1.1.2 *
    ‖W₀ 1 1 0 (firstOrder Q x.t) γ‖

local notation "R₀" => (atRadius hd Q ε h p x w η a)

lemma order_free (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (γ : Γ) :
    W₀ u z v θ γ = W₀ u z 0 (firstOrder Q x.t) γ := by
  rw [component_factor hd Q ε h p x w γ η a u z v θ,
    component_factor hd Q ε h p x w γ η a u z 0 (firstOrder Q x.t)]
  unfold cutOptW rawExact
  rw [copies_scalar_of_isOpt Q L₀ p x w θ γ.2.1,
    copies_scalar_of_isOpt Q L₀ p x w (firstOrder Q x.t) γ.2.1]

lemma atRadius_le (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) (θ : Fin x.t → Fin m) (γ : Γ) :
    ‖W₀ u z v θ γ‖ ≤ R₀ γ := by
  unfold atRadius
  rw [order_free, component_factor hd Q ε h p x w γ η a u z 0 (firstOrder Q x.t),
    norm_mul, norm_mul, norm_pow]
  have := D0.tube_pos hd ε h
  exact mul_le_mul_of_nonneg_right (mul_le_mul (P2cx.mon_le hd ε h u hu _)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)) (norm_nonneg _)

def dartCorrection : ℝ :=
  excess univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀

def dartLoad (q : D8.Dart x) : ℝ :=
  dart univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀ q

theorem dartCorrection_of_space (ht : (space x w (L₀).block.g).card < 4 * ((L₀).block.g + 1)) :
    dartCorrection hd Q ε h p x w η a = 0 := by
  unfold dartCorrection excess
  refine sum_eq_zero fun γ _ => ?_
  rw [contested_empty hd Q ε h p x w ht γ, charge_empty, sub_self, mul_zero]

theorem dartCorrection_zero (ht : x.t < 5 * ((L₀).block.g + 1)) :
    dartCorrection hd Q ε h p x w η a = 0 :=
  dartCorrection_of_space hd Q ε h p x w η a (space_small hd Q ε h x w 4 (by decide) ht)

theorem dartCorrection_le :
    dartCorrection hd Q ε h p x w η a ≤ ∑ q, dartLoad hd Q ε h p x w η a q ^ 2 := by
  refine excess_le_squares univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀ ?_
  intro γ _
  have := D0.tube_pos hd ε h
  unfold atRadius
  positivity

def timeCorrection : ℝ :=
  SCCube.b20C δ₀ * ∑ i, site univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ)
    Q₀ R₀ δ₀ i ^ 2

/-- No small-load assumption. The two errors are independent of the actual
complex point, the shortening variable and the order draw. -/
theorem optional_le_radius (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ₀ ≤
      (∑ γ, W₀ u z v θ γ).re + dartCorrection hd Q ε h p x w η a +
        timeCorrection hd Q ε h p x w η a := by
  rw [show Fibre.optional hd Q ε h p x w η a u z v θ =
      (cutOptGas hd Q ε h p x w η a u z v θ).Z from
    funext (cut_optional_eq_mkDartGas hd Q ε h p x w η a u z v θ hx hw)]
  exact exponent_le_contested univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ)
    (cutOptQ hd Q ε h p x w) R₀ δ₀ (W₀ u z v θ) (fun γ _ => atRadius_le hd Q ε h p x w η a u hu z hz v θ γ)
    (δK_pos hd ε h)

/-- Lift an absolute bound for a bucket to any point of the polydisc. -/
lemma bucket_le (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) (θ : Fin x.t → Fin m) (s : Finset Γ) :
    (∑ γ ∈ s, W₀ u z v θ γ).re ≤ ∑ γ ∈ s, R₀ γ :=
  (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
    (sum_le_sum fun γ _ => atRadius_le hd Q ε h p x w η a u hu z hz v θ γ))

def radialIssue (j : ℕ) : ℝ :=
  issueLoad hd Q ε h p x w η a (fun _ => (τ₀ : ℂ)) (Real.exp (L₀).K.ν : ℂ) j

lemma issue_le_radius (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (j : ℕ) :
    issueLoad hd Q ε h p x w η a u z j ≤ radialIssue hd Q ε h p x w η a j := by
  have ht := D0.tube_pos hd ε h
  have hm (k : A3) : ‖mon k (fun _ => (τ₀ : ℂ))‖ = τ₀ ^ degTotal k := by
    rw [mon, degTotal, pow_add, pow_add, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  refine sum_le_sum fun b _ => ?_
  have aux (k : A3) (l : ℕ) (a₁ a₂ : ℂ) :
      ‖mon k u * z ^ l * a₁ * a₂‖ ≤
        ‖mon k (fun _ => (τ₀ : ℂ)) * (Real.exp (L₀).K.ν : ℂ) ^ l * a₁ * a₂‖ := by
    simp only [norm_mul, norm_pow, hm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
    exact mul_le_mul (P2cx.mon_le hd ε h u hu _)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  unfold rawExactNoMul
  exact aux _ _ _ _


local notation "D₀" => (cutOptQ hd Q ε h p x w)
local notation "g₀" => (PhiConst2.g (Plan.block L₀))
local notation "U₀" => (space x w g₀)
local notation "B₀" => (base F₀ R₀ δ₀)
local notation "depth₀" => (Rivals.remaining (t := Instc.t x + 1) U₀ (2 * (g₀ + 1)))

lemma base_nn : 0 ≤ B₀ := by
  intro γ
  have := D0.tube_pos hd ε h
  change 0 ≤ B₀ γ
  unfold base atRadius
  positivity

/-- Only the layers that can fit in the unreserved part of the word
are needed. All radii and footprints are evaluated before peeling. -/
def rivalPrice (γ : Γ) : ℝ :=
  Rivals.layers univ F₀ D₀ B₀ (depth₀ (F₀ γ) + 1) γ

def rivalCorrection : ℝ :=
  Rivals.correction univ F₀ B₀ (rivalPrice hd Q ε h p x w η a) δ₀

lemma rivalCorrection_le (c : Γ → ℝ) (hc : 0 ≤ c)
    (hs : Rivals.step univ F₀ D₀ B₀ c ≤ c) :
    rivalCorrection hd Q ε h p x w η a ≤ Rivals.correction univ F₀ B₀ c δ₀ := by
  have hb := base_nn hd Q ε h p x w η a
  exact Rivals.correction_mono δ₀ univ F₀ B₀ (δK_pos hd ε h)
    (fun γ => Rivals.layers_nn univ F₀ D₀ B₀ hb (depth₀ (F₀ γ) + 1) γ)
    (fun γ => Rivals.layers_le univ F₀ D₀ B₀ hb hc hs (depth₀ (F₀ γ) + 1) γ)

/-- The signed term pays for the original components once. Only the
increase of the price from additional layers enters its error. -/
theorem optional_le_rivals (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ₀ ≤
      (∑ γ, W₀ u z v θ γ).re + rivalCorrection hd Q ε h p x w η a := by
  let G := cutOptGas hd Q ε h p x w η a u z v θ
  have hZ : Fibre.optional hd Q ε h p x w η a u z v θ = G.Z :=
    funext (cut_optional_eq_mkDartGas hd Q ε h p x w η a u z v θ hx hw)
  rw [hZ]
  refine Rivals.exponent_local G δ₀ B₀ depth₀ (erase_mk _ _ _ _ _) (δK_pos hd ε h)
    (base_nn hd Q ε h p x w η a) ?_ ?_
  · exact fun γ _ => mul_le_mul_of_nonneg_right
      (atRadius_le hd Q ε h p x w η a u hu z hz v θ γ) (Real.exp_pos _).le
  · rintro A γ _ ⟨q,hq⟩ hA
    exact Rivals.less_remaining (by omega) hA (dart_size hd Q ε h p x w γ hq)

/-- Both the unrestricted comparison and the finite recursion apply at
the same point of the polydisc. Either estimate may be tighter. -/
def radialCorrection : ℝ :=
  min (dartCorrection hd Q ε h p x w η a + timeCorrection hd Q ε h p x w η a)
    (rivalCorrection hd Q ε h p x w η a)

theorem optional_le_min (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ₀ ≤
      (∑ γ, W₀ u z v θ γ).re + radialCorrection hd Q ε h p x w η a := by
  have h₁ := optional_le_radius hd Q ε h p x w η a hx hw u hu z hz v θ
  rw [add_assoc] at h₁
  exact sub_le_iff_le_add'.mp (le_min (sub_le_iff_le_add'.mpr h₁) (sub_le_iff_le_add'.mpr
    (optional_le_rivals hd Q ε h p x w η a hx hw u hu z hz v θ)))


/-- Threshold for absorbing any exclusion correction, in time sites. -/
def capacity (δ : ℝ) (k : ℕ) := (k : ℝ) ^ 2 * SCCube.b20C δ

lemma atRadius_nn (γ : Γ) : 0 ≤ R₀ γ := by
  have := D0.tube_pos hd ε h
  unfold atRadius
  positivity

theorem dart_le_time (ht : ((U₀).card : ℝ) ≤ capacity δ₀ (2 * (g₀ + 1))) :
    dartCorrection hd Q ε h p x w η a ≤ timeCorrection hd Q ε h p x w η a := by
  refine excess_le_time univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀
    U₀ (2 * (g₀ + 1)) (fun γ _ => atRadius_nn hd Q ε h p x w η a γ) (by omega) ?_ ht
  rintro γ _ ⟨q,hq⟩
  exact dart_size hd Q ε h p x w γ (contested_sub F₀ D₀ γ hq)

theorem link_le_time (hr : 1 ≤ p.R) {e : ℝ} (he : 0 ≤ e)
    (ht : timeCorrection hd Q ε h p x w η a ≤ e)
    (hu : ((U₀).card : ℝ) ≤ capacity δ₀ (2 * (g₀ + 1)) * e) :
    ∑ γ ∈ u4EOptComps hd Q ε h p x w, R₀ γ ≤ e :=
  mass_le_time univ _ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀ U₀
    (2 * (g₀ + 1)) (fun γ _ => atRadius_nn hd Q ε h p x w η a γ) (by omega)
    (δK_pos hd ε h).le (subset_univ _) (link_size hd Q ε h p x w hr) he ht hu

theorem all_le_time {e : ℝ} (he : 0 ≤ e)
    (ht : timeCorrection hd Q ε h p x w η a ≤ e)
    (hu : ((U₀).card : ℝ) ≤ capacity δ₀ (g₀ + 1) * e) :
    ∑ γ, R₀ γ ≤ e :=
  mass_le_time univ univ F₀ (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ) Q₀ R₀ δ₀ U₀
    (g₀ + 1) (fun γ _ => atRadius_nn hd Q ε h p x w η a γ) (by omega)
    (δK_pos hd ε h).le Subset.rfl (fun γ _ => component_size hd Q ε h p x w γ) he ht hu

end Radius

/-- On words with enough allowance for the available space, the time
square bounds the entire linear sum. If this holds for all admissible
words, the same zero input works for the whole polydisc. -/
theorem p3a_of_time_square {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (hT : ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      FreeSite (plan hd Q ε h).block.g x w →
      ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
      ∀ a : D7.Cover (plan hd Q ε h) p x,
      let e := (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 12
      let g := (plan hd Q ε h).block.g
      timeCorrection hd Q ε h p x w η a ≤ e ∧
      ((space x w g).card : ℝ) ≤ capacity (δK hd ε h) (2 * (g+1)) ∧
      ((space x w g).card : ℝ) ≤ capacity (δK hd ε h) (g+1) * e)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) :
    ∃ r : Input hd Q ε h p x,
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
        linear (play hd Q ε h p x (euStatic hd Q ε h p x) r
          (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 := by
  refine ⟨0, fun w hw hm η hη a θ => ?_⟩
  have hr : play hd Q ε h p x (euStatic hd Q ε h p x) 0
      (Score.view hd Q ε h p x η) a u z v = 0 := by
    funext l
    simp [play, Predict.guard]
  rw [hr, linear_null, zero_add]
  have hn := mul_nonneg (D0.tolerance_pos hd ε h).1.le (P4R.scoreE_nonneg hd Q ε h p x w η a)
  by_cases hf : FreeSite (plan hd Q ε h).block.g x w
  · obtain ⟨ht,hdart,hmass⟩ := hT w hw hm hf η hη a
    have he := (bucket_le hd Q ε h p x w η a u hu z hz v θ univ).trans
      (all_le_time hd Q ε h p x w η a (div_nonneg hn (by norm_num)) ht hmass)
    have hd' := (dart_le_time hd Q ε h p x w η a hdart).trans ht
    refine (optional_le_radius hd Q ε h p x w η a hx hw u hu z hz v θ).trans
      ((add_le_add (add_le_add he hd') ht).trans_eq ?_)
    ring
  · exact (dense_exponent hd Q ε h p x w η a u z v θ hx hw hf).trans (div_nonneg hn (by norm_num))


/-- The domain of the real estimates. At least one live word has a
free site, so a zero policy need not suffice. -/
structure Active {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Prop where
  ok : OK (plan hd Q ε h).K ε p x
  size : x.t < x.P.S.card
  free : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
    FreeSite (plan hd Q ε h).block.g x w

/-- The issuer square need only be checked at the positive endpoint. -/
def RadiusIssues : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, Good x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    ∑ j ∈ range (x.t + 1), radialIssue hd Q ε h p x w η a j ^ 2 ≤
      issueRate hd ε h * scoreE hd Q ε h p x w η a


/-! ## Charging issuers by terminal forecasts -/

section Terminal
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Y" => (P21.Path.Index d x.t × Part d x.t)
local notation "J₀" => (issueSet hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "v₀" => (rawExactNoMul hd Q ε h p x w η a (fun _ => (D0.tube hd ε h : ℂ))
  (Real.exp (RDConst.ν (Plan.K L₀)) : ℂ))

def terminalWeight (j : Fin x.t) : ℝ :=
  altNamed.Wone hd Q ε h p x w η j.rev + altAgyR2.bStat hd Q ε h p x w η j.rev

lemma terminalWeight_nn (j : Fin x.t) : 0 ≤ terminalWeight hd Q ε h p x w η j :=
  add_nonneg (altNamed.Wone_nonneg hd Q ε h p x w η _)
    (altAgyR2.bStat_nonneg hd Q ε h p x w η _)

theorem terminal_paid (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ j, terminalWeight hd Q ε h p x w η j ^ 2 ≤
      2 * (D0.envelope hd ε h + 1) * E₀ := by
  let f := altNamed.Wone hd Q ε h p x w η
  let g := altAgyR2.bStat hd Q ε h p x w η
  have hf : ∑ j, f j ^ 2 ≤ D0.envelope hd ε h * E₀ :=
    altNamed.envelope_paid hd Q ε h p x ht w hw η a
  have hg : ∑ j, g j ^ 2 ≤ E₀ :=
    (altAgyR2.bStat_paid1 hd Q ε h p x ht w hw η a).2
  calc
    _ = ∑ j, (f j + g j) ^ 2 := Equiv.sum_comp Fin.revPerm (fun j => (f j + g j) ^ 2)
    _ ≤ ∑ j, (2 * (f j ^ 2 + g j ^ 2)) := sum_le_sum fun j _ => by
      nlinarith only [sq_nonneg (f j - g j)]
    _ ≤ _ := by rw [← Finset.mul_sum, sum_add_distrib]; linarith only [hf,hg]

/-- The part of the load at site i coming from terminal j. -/
def fromTerminal (i : Fin (x.t+1)) (j : Fin x.t) : ℝ :=
  ∑ b ∈ (J₀ i.val).filter (fun b => b.2.recd.base.tmark = j.val), ‖v₀ b.2‖

lemma radialIssue_sum (hr : 1 ≤ p.R) (i : Fin (x.t+1)) :
    radialIssue hd Q ε h p x w η a i.val = ∑ j, fromTerminal hd Q ε h p x w η a i j := by
  let g := fun b : Y => b.2.recd.base.tmark
  have he : ∀ b ∈ J₀ i.val, g b ∈ range x.t := fun b hb =>
    mem_range.mpr (emptyPredPlaced_tmark_lt hd Q ε h p x hr w (mem_filter.mp hb).1)
  have hs := sum_fiberwise_of_maps_to (g := g) he (fun b => ‖v₀ b.2‖)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  exact hs.symm

theorem issues_schur (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (K : Fin (x.t + 1) → Fin x.t → ℝ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j ≤ A)
    (hcol : ∀ j, ∑ i, K i j ≤ B)
    (hsmall : A * B * (2 * (D0.envelope hd ε h + 1)) ≤ issueRate hd ε h)
    (hloc : ∀ i j, fromTerminal hd Q ε h p x w η a i j ≤
        K i j * terminalWeight hd Q ε h p x w η j) :
    ∑ j ∈ range (x.t + 1), radialIssue hd Q ε h p x w η a j ^ 2 ≤ issueRate hd ε h * E₀ := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hs := Envelope.schur K (terminalWeight hd Q ε h p x w η) ha hb hn (terminalWeight_nn hd Q ε h p x w η) hrow hcol
  refine le_trans ?_ (hs.trans ((mul_le_mul_of_nonneg_left
    (terminal_paid hd Q ε h p x w η a ht hw) (mul_nonneg ha hb)).trans ?_))
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ (issueLoad_nn hd Q ε h p x w η a _ _ _) ?_ _
    change radialIssue hd Q ε h p x w η a i.val ≤ _
    rw [radialIssue_sum hd Q ε h p x w η a hr i]
    exact sum_le_sum fun j _ => hloc i j
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (P4R.scoreE_nonneg hd Q ε h p x w η a)
end Terminal

def window (α : ℝ) {r t : ℕ} (i : Fin r) (j : Fin t) :=
  Real.exp (-α * |((↑i.val - ↑j.val : ℤ) : ℝ)|)

def windowMass (α : ℝ) := (1 + Real.exp (-α)) / (1 - Real.exp (-α))

lemma window_row {r : ℕ} (t : ℕ) {α : ℝ} (hα : 0 < α) (i : Fin r) :
    ∑ j : Fin t, window α i j ≤ windowMass α := by
  let f : Fin t → ℤ := fun j => j.val
  have hinj : Function.Injective f := fun _ _ he => Fin.ext (Int.ofNat_inj.mp he)
  have hs := SCCube.row_sum_exp_abs_le (univ.image f) i.val hα
  rw [sum_image hinj.injOn] at hs
  simpa only [window, f, windowMass, Int.cast_sub, Int.cast_natCast] using hs

lemma window_col {t : ℕ} (r : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin t) :
    ∑ i : Fin r, window α i j ≤ windowMass α := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (window_row r hα j)
  intro i _
  unfold window
  rw [Int.cast_sub, Int.cast_sub, abs_sub_comm]

/-- One terminal and one affected site at a time, with the explicit
Schur constant of (B24). The kernel need not be fitted to each word. -/
def TerminalDecay : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
    (C * windowMass α) ^ 2 * (2 * (D0.envelope hd ε h + 1)) ≤ issueRate hd ε h ∧
  ∀ w : Word d x.t, Good x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (i : Fin (x.t + 1)) (j : Fin x.t),
    fromTerminal hd Q ε h p x w η a i j ≤
      C * window α i j * terminalWeight hd Q ε h p x w η j

theorem issues_of_decay (hdc : TerminalDecay) : RadiusIssues := by
  intro d m hd Q ε h p x hx w hw η hη a
  obtain ⟨C,α,hC,hα,hsmall,hterm⟩ := hdc hd Q ε h p x hx
  obtain ⟨b,_,_,hb⟩ := hx.free
  have ht : 1 ≤ x.t := by have := room_of_free x b hb; omega
  have hm : 0 ≤ C * windowMass α :=
    mul_nonneg hC (div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα.le))))
  rw [sq] at hsmall
  refine issues_schur hd Q ε h p x w η a hx.ok.1 ht hw.1
    (fun i j => C * window α i j) _ _ hm hm
    (fun _ _ => mul_nonneg hC (Real.exp_pos _).le) ?_ ?_ hsmall (hterm w hw η hη a)
  · intro i
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (window_row _ hα i) hC
  · intro j
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (window_col _ hα j) hC

/-- Only words too long for the two-pad estimate require a separate
dart bound. -/
def RadiusDarts : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
    capacity (δK hd ε h) (2 * ((plan hd Q ε h).block.g + 1)) <
      ((space x w (plan hd Q ε h).block.g).card : ℝ) →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    dartCorrection hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The time-site square with the same exclusion charges. -/
def RadiusTimes : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    timeCorrection hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The N16 terminal errors at the positive radii. -/
def RadiusTerminal : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    ∑ γ ∈ n16EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The U4 link errors at the positive radii. -/
def RadiusLinks : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
    2 * ((plan hd Q ε h).block.g + 1) ≤ (space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    capacity (δK hd ε h) (2 * ((plan hd Q ε h).block.g + 1)) *
      ((D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32) <
      ((space x w (plan hd Q ε h).block.g).card : ℝ) →
    ∑ γ ∈ u4EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- Only instances in which a live word can support a short row need
a second, nonzero forecast. -/
def Room {d : ℕ} (g : ℕ) (x : Instc d) : Prop :=
  ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
    2 * (g + 1) ≤ (space x w g).card

/-- The last-issuance estimate, confined to the fourth bucket. One
family of slot coefficients must serve all orders and hidden samples
producing the same view. -/
def SlotOffers : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x → Room (plan hd Q ε h).block.g x →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Offers d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let F := f (Score.view hd Q ε h p x η) a
    AtArrival F ∧
    (∀ b : Word d x.t, Good x b →
      ∑ j ∈ range x.t, (∑ i, ‖F b j i‖) ^ 2 ≤
        (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ).re ≤
        signedOffers F w + (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16


/-- The zero choice works simultaneously on every view if there is
no live word with space for a second pad. -/
theorem slotOffers_all (hoff : SlotOffers)
  : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Offers d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let F := f (Score.view hd Q ε h p x η) a
    AtArrival F ∧
    (∀ b : Word d x.t, Good x b →
      ∑ j ∈ range x.t, (∑ i, ‖F b j i‖) ^ 2 ≤
        (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ).re ≤
        signedOffers F w + (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16 := by
  intro d m hd Q ε h p x hx u hu hu' z hz hz'
  by_cases hr : Room (plan hd Q ε h).block.g x
  · exact hoff hd Q ε h p x hx hr u hu hu' z hz hz'
  refine ⟨fun _ _ => 0, fun η _ a => ⟨fun _ _ _ _ _ => rfl, ?_, ?_⟩⟩
  · intro b _
    have he := P4R.scoreE_nonneg hd Q ε h p x b η a
    have ht := (D0.tolerance_pos hd ε h).2.2.2.1
    simpa using (div_nonneg (mul_nonneg ht.le he) (by norm_num : (0:ℝ) ≤ 4))
  · intro w hw hm
    have ht : (space x w (plan hd Q ε h).block.g).card < 2 * ((plan hd Q ε h).block.g + 1) :=
      lt_of_not_ge fun hge => hr ⟨w,hw,hm,hge⟩
    have hn := div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le
      (P4R.scoreE_nonneg hd Q ε h p x w η a)) (by norm_num : (0:ℝ) ≤ 16)
    simpa [short_empty hd Q ε h p x w hx.ok.1 ht, signedOffers] using hn

/-! ## A forecast shared by all samples with the same view

At each terminal slot list take the least real upper bound on the remaining
signed payment, after its error allowance. The definition includes all live
representatives of the slot list as well as every admissible hidden sample
seen through this view. Empty fibres get value zero. Conditional averages
run over all slots, including failing slots.
-/

section Conditional
variable {d t : ℕ}

/-- Offers made by the conditional expectation process. -/
def conditionalOffers (X : List (Fin d) → ℝ) : Offers d t :=
  fun w j => hedge (P3.condPot t X) ((wordToList w).take j)

lemma arrival_conditional (X : List (Fin d) → ℝ) :
    AtArrival (conditionalOffers (t := t) X) := by
  intro w b j hj hwb
  have he : ((wordToList w).take j).map rawSlot = ((wordToList b).take j).map rawSlot := by
    apply List.ext_getElem
    · simp [wordToList_length]
    intro i hi hi'
    have hi0 : i < j := by simpa [wordToList_length, min_eq_left hj.le] using hi
    simp only [List.getElem_map, List.getElem_take, wordToList, List.getElem_finRange]
    exact hwb ⟨i, hi0.trans hj⟩ hi0
  funext k
  simp only [conditionalOffers, hedge, Predict.step, he]

lemma signed_conditional (hd : 2 ≤ d) (X : List (Fin d) → ℝ) (w : Word d t) :
    X ((wordToList w).map rawSlot) =
      signedOffers (conditionalOffers X) w + P3.ext X t [] := by
  rw [P3.linear_hedge_condPot hd X w, linear_eq_sum_slotMul]
  all_goals rfl

end Conditional

section Worst
def shortSum {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) : ℂ :=
  ∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ


lemma short_bounded {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
    (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w) :
    P8.BM (shortSum hd Q ε h p x a u z w) := by
  unfold shortSum
  refine P8.BM.sum (shortOrMultiOptComps hd Q ε h p x w)
    (f := fun γ (η : D6.Sample (plan hd Q ε h) p x) =>
      cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ)
    fun γ _ => ?_
  have hc : γ.1.1.2 ∈ D8.placements (plan hd Q ε h) p x w := by
    rw [← P21.Occurrence.placed_map (plan hd Q ε h) p x w]
    exact List.mem_map.mpr ⟨_, γ.1.2, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  have he : (fun η => cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ) =
      fun η => mon (D8.uGrade γ.1.1.2) u * z ^ D8.zGrade γ.1.1.2 *
        Fibre.raw hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) i := by
    funext η
    rw [component_factor hd Q ε h p x w γ η a u z 0 (firstOrder Q x.t),
      raw_eq_rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) hx hw i, hi]
    all_goals rfl
  rw [he]
  exact (P8.BM.const _).mul (raw_bounded hd Q ε h p x w a (firstOrder Q x.t) i)

def requests {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (q : Score.View hd Q ε h p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
    (l : List (Fin d)) : Set ℝ :=
  {r | ∃ (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x), x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
    (wordToList w).map rawSlot = l ∧ η.1 ∈ indepSets x.P.G x.P.S ∧ Score.view hd Q ε h p x η = q ∧
    r = (shortSum hd Q ε h p x a u z w η).re - (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16}

def shortValue {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (q : Score.View hd Q ε h p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
    (l : List (Fin d)) : ℝ :=
  sSup (requests hd Q ε h p x q a u z l)

lemma requests_bounded {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (q : Score.View hd Q ε h p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
    (hx : OK (plan hd Q ε h).K ε p x) (l : List (Fin d)) :
    BddAbove (requests hd Q ε h p x q a u z l) := by
  have hb (w : Word d x.t) : ∃ B : ℝ, ∀ η, x.P.live w → ‖shortSum hd Q ε h p x a u z w η‖ ≤ B := by
    by_cases hw : x.P.live w
    · obtain ⟨B, _, hB⟩ := (short_bounded hd Q ε h p x a u z hx w hw).2
      exact ⟨B, fun η _ => hB η⟩
    · exact ⟨0, fun _ hw' => (hw hw').elim⟩
  choose B hB using hb
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨M, ?_⟩
  rintro r ⟨w, η, hw, _, _, _, _, rfl⟩
  have hn : 0 ≤ (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16 :=
    div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le
      (P4R.scoreE_nonneg hd Q ε h p x w η a)) (by norm_num)
  exact (sub_le_self _ hn).trans ((Complex.re_le_norm _).trans
    ((hB w η hw).trans (hM (Set.mem_range_self w))))

end Worst


/-- The uniform slot mean, including failed extensions. -/
def ShortMean : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x → Room (plan hd Q ε h).block.g x →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    P3.ext (shortValue hd Q ε h p x (Score.view hd Q ε h p x η) a u z) x.t [] ≤ 0

/-- Square variation of the conditional averages on the prefix tree. -/
def ShortChanges : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x → Room (plan hd Q ε h).block.g x →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, ∀ b : Word d x.t, Good x b →
    changes (P3.condPot x.t (shortValue hd Q ε h p x (Score.view hd Q ε h p x η) a u z)) b ≤
      (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4

theorem slotOffers_of_mean_changes (hm : ShortMean) (hc : ShortChanges) : SlotOffers := by
  intro d m hd Q ε h p x hx hroom u hu hu' z hz hz'
  refine ⟨fun q a => conditionalOffers (shortValue hd Q ε h p x q a u z), ?_⟩
  intro η hη a
  let q := Score.view hd Q ε h p x η
  let X := shortValue hd Q ε h p x q a u z
  refine ⟨arrival_conditional _, fun b hb => ?_, fun w hw hmask => ?_⟩
  · exact (changes_bound (P3.condPot x.t X) hd b).trans
      (hc hd Q ε h p x hx hroom u hu hu' z hz hz' η hη a b hb)
  · have hle : (shortSum hd Q ε h p x a u z w η).re -
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16 ≤ X ((wordToList w).map rawSlot) :=
      le_csSup (requests_bounded hd Q ε h p x q a u z hx.ok _) ⟨w, η, hw, hmask, rfl, hη, rfl, rfl⟩
    have hm' : P3.ext X x.t [] ≤ 0 := hm hd Q ε h p x hx hroom u hu hu' z hz hz' η hη a
    rw [signed_conditional hd X w] at hle
    exact sub_le_iff_le_add.mp (hle.trans (add_le_of_nonpos_right hm'))

/-- On blocked words all four payments vanish. This also handles
blocked words in an instance which has other, unblocked words. -/
theorem radial_payments {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hl : Active hd Q ε h p x)
    (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x)
    (hD : RadiusDarts) (hT : RadiusTimes) (hN : RadiusTerminal) (hL : RadiusLinks) :
    let r := (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32
    dartCorrection hd Q ε h p x w η a ≤ r ∧
    timeCorrection hd Q ε h p x w η a ≤ r ∧
    (∑ γ ∈ n16EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) ≤ r ∧
    (∑ γ ∈ u4EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) ≤ r := by
  have hn : 0 ≤ (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32 :=
    div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le
      (P4R.scoreE_nonneg hd Q ε h p x w η a)) (by norm_num)
  by_cases hf : FreeSite (plan hd Q ε h).block.g x w
  · refine ⟨?_, hT hd Q ε h p x hl w hw hm hf η hη a,
      hN hd Q ε h p x hl w hw hm hf η hη a, ?_⟩
    · rcases lt_or_ge (capacity (δK hd ε h) (2 * ((plan hd Q ε h).block.g + 1)))
          ((space x w (plan hd Q ε h).block.g).card : ℝ) with ht | ht
      · exact hD hd Q ε h p x hl w hw hm hf ht η hη a
      exact (dart_le_time hd Q ε h p x w η a ht).trans (hT hd Q ε h p x hl w hw hm hf η hη a)
    · by_cases ht : 2 * ((plan hd Q ε h).block.g + 1) ≤ (space x w (plan hd Q ε h).block.g).card
      · rcases lt_or_ge (capacity (δK hd ε h) (2 * ((plan hd Q ε h).block.g + 1)) *
            ((D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32))
            ((space x w (plan hd Q ε h).block.g).card : ℝ) with hu | hu
        · exact hL hd Q ε h p x hl w hw hm hf ht η hη a hu
        exact link_le_time hd Q ε h p x w η a hl.ok.1 hn
          (hT hd Q ε h p x hl w hw hm hf η hη a) hu
      rw [links_empty hd Q ε h p x w hl.ok.1 (lt_of_not_ge ht), sum_empty]
      exact hn
  have hem : (univ : Finset (CutOptComp hd Q ε h p x w)) = ∅ :=
    eq_empty_of_forall_notMem fun γ _ => (hf (free_of_component hd Q ε h p x w γ)).elim
  simp [dartCorrection, excess, timeCorrection, site, n16EOptComps, u4EOptComps, hem, hn]

/-- One allowance for the two numerical buckets and the two corrections.
The full first-order forecast is still signed. -/
def RadiusBudget : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    (∑ γ ∈ n16EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) +
    (∑ γ ∈ u4EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) +
      radialCorrection hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8

/-- A test using only ordinary real weights and disjoint pairs.
No iteration is needed if these prices are available. -/
def PriceTest : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Active hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let F := cutOptF hd Q ε h p x w
    let R := atRadius hd Q ε h p x w η a
    let b := base F R (δK hd ε h)
    ∃ c : CutOptComp hd Q ε h p x w → ℝ, 0 ≤ c ∧
      Rivals.step univ F (cutOptQ hd Q ε h p x w) b c ≤ c ∧
      (∑ γ ∈ n16EOptComps hd Q ε h p x w, R γ) +
      (∑ γ ∈ u4EOptComps hd Q ε h p x w, R γ) +
        Rivals.correction univ F b c (δK hd ε h) ≤
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8

theorem budget_of_price (hP : PriceTest) : RadiusBudget := by
  intro d m hd Q ε h p x hl w hw hm hf η hη a
  obtain ⟨c,hc,hs,hb⟩ := hP hd Q ε h p x hl w hw hm hf η hη a
  exact (add_le_add le_rfl ((min_le_right _ _).trans
    (rivalCorrection_le hd Q ε h p x w η a c hc hs))).trans hb

private lemma four_le {n l d t s r : ℝ}
    (hd : d ≤ r / 32) (ht : t ≤ r / 32) (hn : n ≤ r / 32) (hl : l ≤ r / 32)
    (hs : s ≤ d + t) : n + l + s ≤ r / 8 := by linarith only [hn, hl, hs, hd, ht]

theorem budget_of_separate (hD : RadiusDarts) (hT : RadiusTimes) (hN : RadiusTerminal)
    (hL : RadiusLinks) : RadiusBudget := by
  intro d m hd Q ε h p x hl w hw hm _ η hη a
  obtain ⟨hd',ht,hn,hl'⟩ := radial_payments hd Q ε h p x hl w hw hm η hη a hD hT hN hL
  exact four_le hd' ht hn hl' (min_le_left _ _)

theorem budget_all (hB : RadiusBudget) {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (hl : Active hd Q ε h p x)
    (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) :
    (∑ γ ∈ n16EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) +
    (∑ γ ∈ u4EOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ) +
      radialCorrection hd Q ε h p x w η a ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 := by
  by_cases hf : FreeSite (plan hd Q ε h).block.g x w
  · exact hB hd Q ε h p x hl w hw hm hf η hη a
  have hem : (univ : Finset (CutOptComp hd Q ε h p x w)) = ∅ :=
    eq_empty_of_forall_notMem fun γ _ => (hf (free_of_component hd Q ε h p x w γ)).elim
  have hn : 0 ≤ (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 :=
    div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le
      (P4R.scoreE_nonneg hd Q ε h p x w η a)) (by norm_num)
  unfold radialCorrection
  refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
  simp [dartCorrection, excess, timeCorrection, site, n16EOptComps, u4EOptComps, hem, hn]

private lemma paid_budget {s n l n' l' c t r q e : ℝ}
    (hs : s ≤ r + e / 16) (hn : n ≤ n') (hl : l ≤ l')
    (hb : n' + l' + t ≤ e / 8) (hc : c ≤ q + e / 16) :
    s + n + l + c + t ≤ r + q + e / 4 := by
  linarith only [hs, hn, hl, hb, hc]

/-! ## Assembly -/

private theorem paid_sum {s n l c d t r q e : ℝ}
    (hs : s ≤ r + e / 16) (hn : n ≤ e / 32) (hl : l ≤ e / 32)
    (hc : c ≤ q + e / 16) (hd : d ≤ e / 32) (ht : t ≤ e / 32) :
    s + n + l + c + d + t ≤ r + q + e / 4 := by
  linarith only [hs, hn, hl, hc, hd, ht]

private theorem re_sum_le {α : Type} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re ≤ ∑ i ∈ s, ‖f i‖ :=
  (Complex.re_le_norm _).trans (norm_sum_le _ _)

end P3acx

open P3acx

/-- Conditional P3a at the frozen constants. Only the long-horizon
estimates remain. The avoidance hypothesis is the sibling P2 used in
the same parent assembly. -/
theorem p3a_of_uniform (h2 : P2) (hIssue : ScalarSquare) (hDart : DartSquare)
    (hTime : TimeSquare) (hTerminal : TerminalError) (hLink : LinkError)
    (hShort : ShortOffers) : P3a := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  by_cases hr : 2 * ((plan hd Q ε h).block.g + 1) ≤ x.t
  · have hl : Long hd Q ε h p x u z v := ⟨hx, hr, hn, hex, hu, hu', hz, hz', hv⟩
    obtain ⟨f, hf⟩ := hShort hd Q ε h p x u z v hl
    let s : Input hd Q ε h p x := fun q a _ _ _ => forecast hd (f q a)
    refine ⟨altAgy.rPred hd Q ε h p x + s, fun w hw hm η hη a θ => ?_⟩
    have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
    obtain ⟨harr, hvf, hsf⟩ := hf η hη a
    have hi := fun b hb => hIssue hd Q ε h p x u z v hl b hb η hη a
    have hvr : ∀ b, Good x b →
        variation (altAgy.rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v) b ≤
          (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4 := by
      intro b hb
      refine (variation_le_issues hd Q ε h p x b η a u z hx.1 v).trans ((hi b hb).trans ?_)
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (P4R.scoreE_nonneg hd Q ε h p x b η a)
    have hvs : ∀ b, Good x b →
        variation (s (Score.view hd Q ε h p x η) a u z v) b ≤
          (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4 := by
      intro b hb
      exact (forecast_variation hd _ harr b).trans_le (hvf b hb)
    rw [play_add hd Q ε h p x s η a u z v hvr hvs w hg]
    have ha := h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
    refine (optional_le hd Q ε h p x w η a u z v θ hx hw ha).trans ?_
    rw [altAgy.optComp_sum_partition hd Q ε h p x w]
    simp only [Complex.add_re]
    refine P3acx.paid_sum (scalar_paid hd Q ε h p x w η a u z hx hw v θ (hi w hg))
      ((P3acx.re_sum_le _ _).trans (hTerminal hd Q ε h p x u z v hl w hw hm η hη a θ))
      ((P3acx.re_sum_le _ _).trans (hLink hd Q ε h p x u z v hl w hw hm η hη a θ)) ?_
      (hDart hd Q ε h p x u z v hl w hw hm η hη a θ)
      (hTime hd Q ε h p x u z v hl w hw hm η hη a θ)
    exact (hsf w hw hm θ).trans_eq (congrArg (· + _) (forecast_linear hd _ harr w).symm)
  · exact short_p3a hd Q ε h p x hx (lt_of_not_ge hr) u z v

/-- Assembly at the installed radii. The two real estimates are
independent of the complex point. Only the signed slot offers use the
complex markers. -/
theorem p3a_proof_cx (hIssue : RadiusIssues) (hBudget : RadiusBudget)
    (hShort : SlotOffers) : P3a := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  by_cases hf0 : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
      FreeSite (plan hd Q ε h).block.g x w
  · have hl : Active hd Q ε h p x := ⟨hx, hn, hf0⟩
    obtain ⟨f, hf⟩ := slotOffers_all hShort hd Q ε h p x hl u hu hu' z hz hz'
    let s : Input hd Q ε h p x := fun q a _ _ _ => forecast hd (f q a)
    refine ⟨altAgy.rPred hd Q ε h p x + s, fun w hw hm η hη a θ => ?_⟩
    have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
    obtain ⟨harr, hvf, hsf⟩ := hf η hη a
    have hi (b : Word d x.t) (hb : Good x b) :
        ∑ j ∈ range (x.t + 1), issueLoad hd Q ε h p x b η a u z j ^ 2 ≤
          issueRate hd ε h * scoreE hd Q ε h p x b η a := by
      refine le_trans ?_ (hIssue hd Q ε h p x hl b hb η hη a)
      exact sum_le_sum fun j _ => pow_le_pow_left₀
        (issueLoad_nn hd Q ε h p x b η a u z j)
        (issue_le_radius hd Q ε h p x b η a u hu' z hz' j) 2
    have hvr : ∀ b, Good x b →
        variation (altAgy.rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z v) b ≤
          (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4 := by
      intro b hb
      refine (variation_le_issues hd Q ε h p x b η a u z hx.1 v).trans ((hi b hb).trans ?_)
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (P4R.scoreE_nonneg hd Q ε h p x b η a)
    have hvs : ∀ b, Good x b →
        variation (s (Score.view hd Q ε h p x η) a u z v) b ≤
          (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4 := by
      intro b hb
      exact (forecast_variation hd _ harr b).trans_le (hvf b hb)
    rw [play_add hd Q ε h p x s η a u z v hvr hvs w hg]
    refine (optional_le_min hd Q ε h p x w η a hx hw u hu' z hz' v θ).trans ?_
    rw [altAgy.optComp_sum_partition hd Q ε h p x w]
    simp only [Complex.add_re]
    refine P3acx.paid_budget (scalar_paid hd Q ε h p x w η a u z hx hw v θ (hi w hg))
      (bucket_le hd Q ε h p x w η a u hu' z hz' v θ _)
      (bucket_le hd Q ε h p x w η a u hu' z hz' v θ _)
      (budget_all hBudget hd Q ε h p x hl w hw hm η hη a) ?_
    have ho : altAgy.cutOptW hd Q ε h p x w η a u z v θ =
        altAgy.cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) :=
      funext (order_free hd Q ε h p x w η a u z v θ)
    rw [ho]
    exact (hsf w hw hm).trans_eq (congrArg (· + _) (forecast_linear hd _ harr w).symm)
  · exact dense_p3a hd Q ε h p x hx
      (fun w hw hm hf => hf0 ⟨w, hw, hm, hf⟩) u z v

/-- The disjoint-pair price test yields the same frozen conclusion. -/
theorem p3a_of_price (hDecay : TerminalDecay) (hPrice : PriceTest)
    (hMean : ShortMean) (hChanges : ShortChanges) : P3a :=
  p3a_proof_cx (issues_of_decay hDecay) (budget_of_price hPrice) (slotOffers_of_mean_changes hMean hChanges)

/-- A fully specified choice of offers, using only scalar tests. -/
theorem p3a_of_mean_changes (hIssue : RadiusIssues) (hDart : RadiusDarts)
    (hTime : RadiusTimes) (hTerminal : RadiusTerminal) (hLink : RadiusLinks)
    (hMean : ShortMean) (hChanges : ShortChanges) : P3a :=
  p3a_proof_cx hIssue (budget_of_separate hDart hTime hTerminal hLink)
    (slotOffers_of_mean_changes hMean hChanges)

end CritFPTAS.CA1V2J.P16.P16K
end
