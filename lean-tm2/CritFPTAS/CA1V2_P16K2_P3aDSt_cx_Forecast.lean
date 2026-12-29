import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K2_Skeptic
import CritFPTAS.CA1V2_P16K_P2_cx_Sites
import CritFPTAS.CA1V2_P16K_P3a_cx
import CritFPTAS.CA1V2_P16_alt_agy_OptShort
import CritFPTAS.CA1V2_P16_alt_agy_OptVar
import CritFPTAS.CA1V2_P16K_v2_cx_Base
import CritFPTAS.CA1V2_P16K_v2_cx_Issue
import CritFPTAS.CA1V2_P16K_P4_cx
import CritFPTAS.CA1V2_P12_alt_codex_Caps

/-!
# P16K2. Route S on the time sites

Sources are combination.md:52–92 and reports/P16K2-skeptic.md §§3.2, 4.1.

The conditional assembly at the end uses five estimates. TimeDegrees
bounds coefficients at a fixed insertion degree and can be obtained from
TimeProfiles. TerminalTails controls deletion by a distant obstacle.
TerminalDegrees and LinkDegrees price the two scalar errors. ShortTable
is a view-measurable issuing table with a graded error bound. For a purely
absolute estimate of short rows, of_degrees instead uses ShortDegrees.
The weaker endpoint hypotheses are isolated in of_tables. The alternative
of_cycles charges both higher-degree families to a single reference bound.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

namespace TimeCX
open altAgy altAgy.W2 P16K.P3acx

/-! ## Integrating predictable coefficients along slot prefixes -/

section Doob
variable {d t : ℕ}

/-- The running linear gain, defined even on prefixes with no live continuation. -/
def gain (r : List (Fin d) → Fin d → ℂ) : List (Fin d) → ℝ :=
  pathSum fun s k => (linIncB id (r s) k).re

lemma inc_eq (r : Fin d → ℂ) (k : Fin d) :
    (linIncB id r k).re = (∑ i, (r i).re) - d * (r k).re := by
  have he : linIncB id r k = (∑ i, r i) - (d : ℂ) * r k := by
    simp only [linIncB, id_eq, slotMul, sub_mul, one_mul, sum_sub_distrib, ite_mul,
      mul_ite, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [he, Complex.sub_re, Complex.re_sum, Complex.mul_re]
  simp

lemma gain_step (r : List (Fin d) → Fin d → ℂ) (s : List (Fin d)) (k : Fin d) :
    gain r (s ++ [k]) = gain r s + (linIncB id (r s) k).re :=
  pathSum_concat _ _

/-- All extensions, including failing slots, give the same mean gain. -/
theorem ext_gain (hd : 2 ≤ d) (r : List (Fin d) → Fin d → ℂ) (n : ℕ) (s : List (Fin d)) :
    P16K.P3.ext (gain r) n s = gain r s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [P16K.P3.ext]
    simp only [ih, gain_step, inc_eq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sub_self, add_zero]
    exact mul_div_cancel_left₀ _ hd'

theorem gain_linear (r : List (Fin d) → Fin d → ℂ) (lp : Policy d)
    (hr : ∀ l, r (l.map rawSlot) = lp l) (w : Word d t) :
    gain r ((wordToList w).map rawSlot) = linear lp w := by
  suffices ∀ l : List (Letter d), gain r (l.map rawSlot) =
      pathSum (ReL rawSlot (fun _ => True) lp) l from this _
  intro l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.map_append, List.map_singleton, gain_step, ih, hr, pathSum_concat]
    simp only [ReL, frozen, if_true]
    rfl

/-- Exact variance of the real slot multiplier, retaining the centering term. -/
theorem inc_variance (hd : 2 ≤ d) (r : Fin d → ℂ) :
    (∑ k, (linIncB id r k).re ^ 2) / d =
      d * (∑ i, (r i).re ^ 2) - (∑ i, (r i).re) ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [inc_eq, sub_sq, mul_pow, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- The variance price is at most d times the ordinary variation. -/
theorem gain_changes (hd : 2 ≤ d) (r : List (Fin d) → Fin d → ℂ) (lp : Policy d)
    (hr : ∀ l, r (l.map rawSlot) = lp l) (w : Word d t) :
    changes (P16K.P3.condPot t (gain r)) w ≤ d * variation lp w := by
  have he : P16K.P3.condPot t (gain r) = gain r := funext fun _ => ext_gain hd r _ _
  rw [he, changes, variation, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [moveSq, Predict.step, gain_step, add_sub_cancel_left, hr, inc_variance hd]
  refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _)
  exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)

end Doob

section Gas
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "W₀" => (optW hd Q ε h p x w η a u z v θ)
local notation "δ₀" => (δK hd ε h)

/-- On the extended site set the sum has no dart exclusion correction. -/
theorem first_order (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    (∑ C : Connected.Piece (Site' x), Connected.coeff Z₀ C.val) = ∑ γ : Γ, W₀ γ := by
  let lo : LinearOrder (Site' x) :=
    LinearOrder.lift' (Fintype.equivFin (Site' x)) (Fintype.equivFin (Site' x)).injective
  have hs := @DartHardCore.mkDartGas_signed_sum_diff_le (Site' x) PEmpty Γ _ _ _ _ lo
    (optCompFinset hd Q ε h p x w) (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ)
    (fun _ : Γ => (∅ : Finset PEmpty)) W₀ 0 0 le_rfl le_rfl (fun q => PEmpty.elim q)
  simp only [card_empty, pow_zero, sub_self, mul_zero, sum_const_zero] at hs
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw,
    ← sum_optCompFinset hd Q ε h p x w W₀]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hs)

/-- At each time site take the price on the full support, including the darts. -/
theorem time_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    timeQS hd Q ε h p x w η a u z v θ δ₀ ≤ optTimeSq hd Q ε h p x w η a u z v θ := by
  unfold timeQS optTimeSq
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  refine sum_le_sum fun i _ => pow_le_pow_left₀
    (sum_nonneg fun C _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ 2
  have hs := DartHardCore.mkDartGas_load_le
    (optCompFinset hd Q ε h p x w) (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ)
    (fun _ : Γ => (∅ : Finset PEmpty)) W₀ (δ := δ₀) (α := 0) le_rfl
    (fun q => PEmpty.elim q) (Sum.inl i)
  simp only [card_empty, pow_zero, mul_one] at hs
  refine hs.trans_eq (sum_congr ?_ fun _ _ => rfl)
  ext γ
  rw [mem_filter, mem_filter]
  simp [mem_optCompFinset, footprint'_eq_union, optF]

end Gas

/-! ## Prices before the instance -/

section Prices
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "C₀" => (D0.envelope hd ε h)
local notation "Γ₀" => (altOpusPI.Γ_PI hd ε h)
local notation "B₀" => (P4cx.budget hd ε h)

/-- Price of a single distinguished input degree, including its count. -/
def rate := r₀ * B₀
local notation "R₀" => (rate hd ε h)

/-- A scalar component uses one degree. A link or a short row can
alternatively keep two powers of the activity ratio. -/
def massRate := max R₀ ((r₀ / a₀) ^ 2)

lemma rate_le_mass : R₀ ≤ massRate hd ε h := le_max_left _ _

lemma ratio_le_mass : (r₀ / a₀) ^ 2 ≤ massRate hd ε h := le_max_right _ _

lemma rate_pos : 0 < R₀ := mul_pos (D0.tube_pos hd ε h) (P4cx.budget_pos hd ε h)

lemma rate_small : R₀ ≤ 1 / 4 := by
  unfold rate
  linarith only [(P4cx.prices hd ε h).1]

lemma reference_price : D0.reference hd ε h τ₀ * B₀ ≤ C₀ := by
  have hΓ := P4cx.Γ_pos hd ε h
  have hE := D0.envelope_pos hd ε h
  have hs : D0.small hd ε ≤ 1 / 64 := by
    linarith only [altNamed.small_le_quarter hd ε h,
      mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))]
  have href : D0.reference hd ε h τ₀ ≤ (1 / 64) / (2 * Γ₀) :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans hs) (by positivity)
  refine (mul_le_mul_of_nonneg_right href (P4cx.budget_pos hd ε h).le).trans ?_
  unfold P4cx.budget
  field_simp
  linarith

/-- A singleton test of the universal activity bound fixes both square constants. -/
theorem activity_price : (a₀ * B₀) ^ 2 ≤ (τ₀).ξ30 / 9 ∧ (a₀ * B₀) ^ 2 ≤ (τ₀).ξ := by
  let q : Unit → ℝ := fun _ => a₀ * B₀
  let src := D0.source hd ε h τ₀
  have hp := (D0.activity hd ε h).choose_spec
  have hb := (P4cx.budget_pos hd ε h).le
  have hn : ∀ i, 0 ≤ q i := fun _ => mul_nonneg hp.1.le hb
  have hc : ConcreteB.CycEnv q a₀ src.ρ₀ src.Ccyc 1 := by
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => B₀, fun _ => B₀, 1,
      fun _ => le_rfl, hn, fun _ _ => hb, fun _ => hb, zero_le_one, le_rfl, ?_, ?_, ?_⟩
    · intro i
      simp [q]
    · intro i
      simp
    · simpa only [Fintype.sum_unique, pow_one, src, D0.source] using reference_price hd ε h
  have hl : ConcreteB.LoadEnv q a₀ src 1 := by
    refine ⟨q, fun _ => 0, fun _ => 0, fun _ => by simp, hc, ?_, ?_⟩
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun σ => Empty.elim σ,
        fun _ => le_rfl, fun σ => Empty.elim σ, fun σ => Empty.elim σ, zero_le_one,
        fun _ => by simp, fun σ => Empty.elim σ, ?_⟩
      simp [src, D0.source, (D0.envelope_pos hd ε h).le]
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, Empty.elim,
        fun _ => 0, fun _ => 0, fun _ _ _ => Subsingleton.elim .., fun i => Empty.elim i,
        fun _ => le_rfl, fun _ => le_rfl, zero_le_one, fun i => Empty.elim i, fun _ => by simp,
        ?_, fun _ => by simp⟩
      simp [src, D0.source, (D0.envelope_pos hd ε h).le]
  have hq := hp.2.2.2.1 q a₀ 1 hp.1.le le_rfl hc
  have hv := hp.2.2.2.2.2.2 q a₀ 1 hp.1.le le_rfl hn hl
  simpa only [q, Fintype.sum_unique, mul_one] using And.intro hq hv

include hd in
lemma stage_floor : 512 * (d : ℝ) ≤ altNamed.stageUnit d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (d : ℝ) ≤ P12.stageBase d := by
    refine le_trans ?_ (P12.altCodex.stage_floor hd)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    nlinarith only [hd', mul_nonneg (sq_nonneg (d : ℝ)) (Nat.cast_nonneg (α := ℝ) d)]
  have hp : 2048 * (d : ℝ) ≤ P12.altCodex.stagePrice d :=
    mul_le_mul_of_nonneg_left hs (by norm_num)
  unfold altNamed.stageUnit
  nlinarith only [hp, hd', P12.altCodex.stagePrice_one d]

lemma rate_variation_pair : d * (4 * R₀ ^ 2) ≤ (τ₀).ξ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := D0.tube_pos hd ε h
  have hb := P4cx.budget_pos hd ε h
  have h1 : 2 * (d : ℝ) * r₀ ≤ a₀ := by
    have h2 := mul_le_mul_of_nonneg_right (stage_floor hd) hr.le
    linarith only [h2, altOpusPI.stage_tube hd ε h, (D0.activity hd ε h).choose_spec.1]
  calc
    _ = (4 * (d : ℝ)) * R₀ ^ 2 := by ring
    _ ≤ (2 * (d : ℝ) * R₀) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ ≤ (a₀ * B₀) ^ 2 := by
      unfold rate
      rw [← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hb.le) 2
    _ ≤ _ := (activity_price hd ε h).2

lemma rate_variation : d * R₀ ^ 2 ≤ (τ₀).ξ := by
  linarith only [rate_variation_pair hd ε h, (D0.tolerance_pos hd ε h).2.2.2.1]

lemma rate_time (h3 : T3 hd ε h) :
    SCCube.b20C (δK hd ε h) * R₀ ^ 2 ≤ (τ₀).χ / 72 := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have hc := (V2CX.b20_pos hd ε h).le
  have he : R₀ = (r₀ / a₀) * (a₀ * B₀) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']; rfl
  rw [he, mul_pow]
  have hmul := mul_le_mul_of_nonneg_left (activity_price hd ε h).1
    (mul_nonneg (sq_nonneg (r₀ / a₀)) hc)
  linarith only [hmul, load_le hd ε h h3, mul_nonneg (sq_nonneg (r₀ / a₀)) hc]

lemma sig_room : 8 * d * B₀ ≤ sigPrice hd ε h := by
  have hg := P4cx.Γ_pos hd ε h
  have hc := (D0.envelope_pos hd ε h).le
  have he := Real.one_le_exp (mul_nonneg (D0.small_pos hd h).le
    (show (0 : ℝ) ≤ (altAgyR2.G_R2 hd ε : ℝ) + 1 by positivity))
  unfold sigPrice
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (altOpusPI.C_PI_pos hd ε h).le (by positivity)) (by positivity)) he)
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (altOpusPI.C_PI_pos hd ε h).le (by positivity)) (by simp))
  have hC : 512 * (d : ℝ) * Γ₀ ≤ altOpusPI.C_PI hd ε h :=
    (mul_le_mul_of_nonneg_right (stage_floor hd) hg.le).trans
      (le_mul_of_one_le_right (mul_nonneg (altNamed.stageUnit_pos d).le hg.le) (le_max_left _ _))
  calc
    8 * d * B₀ = 512 * (d : ℝ) * Γ₀ * C₀ := by unfold P4cx.budget; ring
    _ ≤ _ := mul_le_mul hC (le_add_of_nonneg_left zero_le_one) hc (altOpusPI.C_PI_pos hd ε h).le

lemma rate_linear (h3 : T3 hd ε h) :
    (d : ℝ) * R₀ * cPiB25 d ≤ (τ₀).χ / 64 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hcp := altAgyR2.cPiB25_pos d
  have hp := sigPrice_pos hd ε h
  have ht := (le_div_iff₀ (by positivity : 0 < 8 * cPiB25 d * sigPrice hd ε h)).mp h3.1
  have hl := ht.trans (mul_le_of_le_one_right hχ.le (min_le_left _ _))
  have hm := mul_le_mul_of_nonneg_left (sig_room hd ε h)
    (mul_nonneg (D0.tube_pos hd ε h).le hcp.le)
  unfold rate
  linarith only [hl,hm]

lemma ratio_paid (h3 : T3 hd ε h) : (r₀ / a₀) ^ 2 ≤ (τ₀).χ / 64 := by
  have hδ := δK_pos hd ε h
  let D : ℝ := min (1 / 8) (δK hd ε h / 4)
  have hD : 0 < D := lt_min (by norm_num) (by positivity)
  have hu : D ≤ 1 / 8 := min_le_left _ _
  have hdv : 4 ≤ 2 / D := (le_div_iff₀ hD).mpr (by linarith only [hu])
  have hb : 8 ≤ SCCube.b20C (δK hd ε h) := by
    change 8 ≤ 4 + 2 / D
    linarith only [hdv]
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hy := (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg (r₀ / a₀)) (V2CX.b20_pos hd ε h).le)
    (le_add_of_nonneg_right hξ.le)).trans (load_le hd ε h h3)
  linarith only [hy, mul_le_mul_of_nonneg_left hb (sq_nonneg (r₀ / a₀))]

lemma rate_issue (h3 : T3 hd ε h) : R₀ ^ 2 ≤ issueRate hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcp : 1 ≤ cPiB25 d := by unfold cPiB25; exact_mod_cast (show 1 ≤ 2 + piCountCK d by omega)
  have hc := altAgyR2.cPiB25_pos d
  have hχ := (D0.tolerance_pos hd ε h).1
  have hr := rate_pos hd ε h
  refine le_min ?_ ?_
  · have hs := (activity_price hd ε h).2
    have h1 := mul_le_mul_of_nonneg_right (stage_floor hd) (D0.tube_pos hd ε h).le
    have hut : 2 * r₀ ≤ a₀ := by
      linarith only [h1, altOpusPI.stage_tube hd ε h,
        mul_le_mul_of_nonneg_right hd' (D0.tube_pos hd ε h).le, (D0.activity hd ε h).choose_spec.1]
    have hs' : 2 * R₀ ≤ a₀ * B₀ := by
      rw [rate, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hut (P4cx.budget_pos hd ε h).le
    linarith only [hs, pow_le_pow_left₀ (by positivity) hs' 2]
  · have hd0 : (0 : ℝ) < d := by linarith
    refine (le_div_iff₀ (by positivity)).mpr ?_
    have he := pow_le_pow_left₀ (by positivity) (rate_linear hd ε h h3) 2
    have h1 := mul_le_mul_of_nonneg_left (show cPiB25 d ≤ cPiB25 d ^ 2 by nlinarith)
      (sq_nonneg ((d : ℝ) * R₀))
    linarith only [he, h1, sq_nonneg (τ₀).χ]

end Prices

/-! ## One positive endpoint for all complex choices -/

section Point
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "q₀" => (Score.view hd Q ε h p x)
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "r₁" => (rPred hd Q ε h p x)

/-- Use the issuing-time prescription, evaluated using just the exposed slots. -/
def offers (q : V₀) (a : A₀) (u : U3) (z v : ℂ) (s : List (Fin d)) : Fin d → ℂ :=
  r₁ q a u z v (s.map fun k => (Equiv.refl _, k))

lemma offers_map (q : V₀) (a : A₀) (u : U3) (z v : ℂ) (l : List (Letter d)) :
    offers hd Q ε h p x q a u z v (l.map rawSlot) = r₁ q a u z v l := by
  have he : ((l.map rawSlot).map fun k => (Equiv.refl _, k) : List (Letter d)).map rawSlot =
      l.map rawSlot := by rw [List.map_map]; exact List.map_id _
  funext i
  unfold offers rPred
  simp only [he, List.length_map]

def potential (u : U3) (z v : ℂ) (q : V₀) (a : A₀) : List (Fin d) → ℝ :=
  gain (offers hd Q ε h p x q a u z v)

lemma zero_mean (u : U3) (z v : ℂ) (q : V₀) (a : A₀) :
    P16K.P3.ext (potential hd Q ε h p x u z v q a) x.t [] = 0 :=
  (ext_gain hd (offers hd Q ε h p x q a u z v) x.t []).trans rfl

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "A₁" => (atRadius hd Q ε h p x w η a)
local notation "J₀" => (radialIssue hd Q ε h p x w η a)

def sitePrice (γ : Γ) : ℝ :=
  A₁ γ * Real.exp (δ₀ * ((footprint' L₀ x γ.1.1.2).card : ℝ))

def siteLoad (i : Fin (x.t + 1)) : ℝ :=
  ∑ γ ∈ univ.filter (fun γ => i ∈ F₀ γ), sitePrice hd Q ε h p x w η a γ

lemma radial_le_site (γ : Γ) : A₁ γ ≤ sitePrice hd Q ε h p x w η a γ :=
  le_mul_of_one_le_right (atRadius_nn hd Q ε h p x w η a γ)
    (Real.one_le_exp (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))

lemma site_nn (γ : Γ) : 0 ≤ sitePrice hd Q ε h p x w η a γ :=
  (atRadius_nn hd Q ε h p x w η a γ).trans (radial_le_site hd Q ε h p x w η a γ)

lemma load_nn (i : Fin (x.t + 1)) : 0 ≤ siteLoad hd Q ε h p x w η a i :=
  sum_nonneg fun γ _ => site_nn hd Q ε h p x w η a γ

def IssueSquare : Prop := ∑ j ∈ range (x.t + 1), J₀ j ^ 2 ≤ R₀ ^ 2 * E₀ w η a
def SiteSquare : Prop := ∑ i, siteLoad hd Q ε h p x w η a i ^ 2 ≤ R₀ ^ 2 * E₀ w η a

/-- The terminal, link and short-row sums can each use this first-power bound. -/
def Mass (s : Finset Γ) : Prop := ∑ γ ∈ s, A₁ γ ≤ massRate hd ε h * E₀ w η a

lemma mass_empty (s : Finset Γ) (hs : s = ∅) : Mass hd Q ε h p x w η a s := by
  rw [Mass, hs, sum_empty]
  exact mul_nonneg ((rate_pos hd ε h).le.trans (rate_le_mass hd ε h))
    (P4R.scoreE_nonneg hd Q ε h p x w η a)

lemma issue_le (hi : IssueSquare hd Q ε h p x w η a)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    ∑ j ∈ range (x.t + 1), issueLoad hd Q ε h p x w η a u z j ^ 2 ≤ R₀ ^ 2 * E₀ w η a :=
  (sum_le_sum fun j _ => pow_le_pow_left₀ (issueLoad_nn hd Q ε h p x w η a u z j)
    (issue_le_radius hd Q ε h p x w η a u hu z hz j) 2).trans hi

theorem variation_paid (hr : 1 ≤ p.R) (hi : IssueSquare hd Q ε h p x w η a)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ) :
    changes (P16K.P3.condPot x.t (potential hd Q ε h p x u z v (q₀ η) a)) w ≤
      allowance hd Q ε h p x (euStatic hd Q ε h p x) (q₀ η) a w := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  refine (gain_changes hd _ _ (offers_map hd Q ε h p x (q₀ η) a u z v) w).trans ?_
  change _ ≤ (τ₀).ξ * E₀ w η a
  refine (mul_le_mul_of_nonneg_left ((variation_le_issues hd Q ε h p x w η a u z hr v).trans
    (issue_le hd Q ε h p x w η a hi u hu z hz)) (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rate_variation hd ε h) he

theorem square_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : T3 hd ε h)
    (hs : SiteSquare hd Q ε h p x w η a)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    SCCube.b20C δ₀ * timeQS hd Q ε h p x w η a u z v θ δ₀ ≤ (τ₀).χ * E₀ w η a / 72 := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hs' : timeQS hd Q ε h p x w η a u z v θ δ₀ ≤ R₀ ^ 2 * E₀ w η a := by
    refine (time_le hd Q ε h p x w η a u z v θ hx hw).trans ?_
    rw [timeSq_eq_cut]
    refine le_trans (sum_le_sum fun i _ => ?_) hs
    exact pow_le_pow_left₀ (sum_nonneg fun γ _ => cutOptPrice_nonneg hd Q ε h p x w η a u z v θ γ)
      (sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right
        (atRadius_le hd Q ε h p x w η a u hu z hz v θ γ) (Real.exp_pos _).le) 2
  refine (mul_le_mul_of_nonneg_left hs' (V2CX.b20_pos hd ε h).le).trans ?_
  rw [← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (rate_time hd ε h h3) he

lemma rate_mass (h3 : T3 hd ε h) : massRate hd ε h ≤ (τ₀).χ / 64 := by
  refine max_le ?_ (ratio_paid hd ε h h3)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hcp : 1 ≤ cPiB25 d := by unfold cPiB25; exact_mod_cast (show 1 ≤ 2 + piCountCK d by omega)
  have hr := rate_pos hd ε h
  exact (le_mul_of_one_le_left hr.le hd').trans
    ((le_mul_of_one_le_right (by positivity) hcp).trans (rate_linear hd ε h h3))

theorem mass_paid (h3 : T3 hd ε h) (s : Finset Γ) (hs : Mass hd Q ε h p x w η a s)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ γ ∈ s, cutOptW hd Q ε h p x w η a u z v θ γ).re ≤ (τ₀).χ * E₀ w η a / 64 := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hb := rate_mass hd ε h h3
  refine ((bucket_le hd Q ε h p x w η a u hu z hz v θ s).trans hs).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hb he

theorem point_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : T3 hd ε h)
    (hi : IssueSquare hd Q ε h p x w η a) (hs : SiteSquare hd Q ε h p x w η a)
    (hn : Mass hd Q ε h p x w η a (n16EOptComps hd Q ε h p x w))
    (hl : Mass hd Q ε h p x w η a (u4EOptComps hd Q ε h p x w))
    (hc : Mass hd Q ε h p x w η a (shortOrMultiOptComps hd Q ε h p x w))
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ C : Connected.Piece (Site' x),
        Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val).re +
      SCCube.b20C δ₀ * timeQS hd Q ε h p x w η a u z v θ δ₀ +
        P16K.P3.ext (potential hd Q ε h p x u z v (q₀ η) a) x.t [] ≤
      potential hd Q ε h p x u z v (q₀ η) a ((wordToList w).map rawSlot) +
        (τ₀).χ * E₀ w η a / 8 := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hpred := scalar_paid hd Q ε h p x w η a u z hx hw v θ
    ((issue_le hd Q ε h p x w η a hi u hu z hz).trans
      (mul_le_mul_of_nonneg_right (rate_issue hd ε h h3) he))
  have herr := fun s hmass => mass_paid hd Q ε h p x w η a h3 s hmass u hu z hz v θ
  rw [first_order hd Q ε h p x w η a u z v θ hx hw, zero_mean, add_zero]
  change optSignedSum hd Q ε h p x w η a u z v θ + _ ≤ gain _ _ + _
  rw [signedSum_partition_four, gain_linear _ _ (offers_map hd Q ε h p x (q₀ η) a u z v) w]
  linarith only [hpred, herr _ hn, herr _ hl, herr _ hc,
    square_paid hd Q ε h p x w η a hx hw h3 hs u hu z hz v θ,
    mul_nonneg (D0.tolerance_pos hd ε h).1.le he]

end Point

/-! ## When the time square pays the whole first order term -/

section Density
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "g₀" => (PhiConst2.g (Plan.block L₀))
local notation "U₀" => (space x w g₀)
local notation "R₀" => (rate hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "S₀" => (sitePrice hd Q ε h p x w η a)
local notation "q₀" => (siteLoad hd Q ε h p x w η a)

lemma score_one : 1 ≤ E₀ :=
  scoreB26_ge_one _ _ _ _ (fun b _ _ a => euStatic_nonneg hd Q ε h p x b a _)
    (obstacle_ge hd ε) w η a

def Sparse : Prop := (((g₀ + 1 : ℕ) : ℝ) ^ 2 * E₀) < ((U₀).card : ℝ)

lemma sparse_length (hs : Sparse hd Q ε h p x w η a) :
    (g₀ + 1) ^ 2 + (g₀ + 1) < x.t := by
  have hs' : (((g₀ + 1 : ℕ) : ℝ) ^ 2) < ((U₀).card : ℝ) :=
    (le_mul_of_one_le_right (sq_nonneg _) (score_one hd Q ε h p x w η a)).trans_lt hs
  have hn : (g₀ + 1) ^ 2 < (U₀).card := by exact_mod_cast hs'
  have := space_le x w (show 1 ≤ g₀ from le_trans (by decide : 1 ≤ 2) (two_le_plan_g hd Q ε h))
  omega

lemma mass_of_square (s : Finset Γ) (hs : SiteSquare hd Q ε h p x w η a)
    (hu : ¬ Sparse hd Q ε h p x w η a) : Mass hd Q ε h p x w η a s := by
  have hk : 0 < (((g₀ + 1 : ℕ) : ℝ)) := by positivity
  have he := zero_le_one.trans (score_one hd Q ε h p x w η a)
  have hr := rate_pos hd ε h
  have hb := incidence_cauchy univ s F₀ S₀ U₀ (g₀ + 1)
    (subset_univ _) (fun γ _ => site_nn hd Q ε h p x w η a γ)
    (fun γ _ => component_size hd Q ε h p x w γ)
  unfold Mass
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_le_mass hd ε h) he)
  refine (sum_le_sum fun γ _ => radial_le_site hd Q ε h p x w η a γ).trans ?_
  apply (mul_le_mul_iff_right₀ hk).mp
  apply le_of_sq_le_sq _ (by positivity)
  unfold Sparse at hu
  exact hb.trans ((mul_le_mul (not_lt.mp hu) hs (sum_nonneg fun i _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring))

lemma empty_of_closed (hf : ¬ FreeSite g₀ x w) : (univ : Finset Γ) = ∅ :=
  eq_empty_of_forall_notMem fun γ _ => hf (free_of_component hd Q ε h p x w γ)

lemma square_of_closed (hf : ¬ FreeSite g₀ x w) : SiteSquare hd Q ε h p x w η a := by
  have hn := mul_nonneg (sq_nonneg R₀) (P4R.scoreE_nonneg hd Q ε h p x w η a)
  simpa [SiteSquare, siteLoad, empty_of_closed hd Q ε h p x w hf] using hn

/-- When the square estimate suffices uniformly, choose the same zero
potential on every view, even for histories that have already failed. -/
lemma ext_zero {d : ℕ} (k : ℕ) (l : List (Fin d)) : P3.ext (fun _ => 0) k l = 0 := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp [P3.ext, ih]

lemma changes_zero {d t : ℕ} (b : Word d t) :
    changes (P3.condPot t (fun _ => 0)) b = 0 := by
  simp [changes, moveSq, Predict.step, P3.condPot, ext_zero]

theorem zero_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : T3 hd ε h)
    (hs : SiteSquare hd Q ε h p x w η a)
    (hdense : FreeSite g₀ x w → ¬ Sparse hd Q ε h p x w η a)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ C : Connected.Piece (Site' x),
        Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val).re +
      SCCube.b20C (δK hd ε h) * timeQS hd Q ε h p x w η a u z v θ (δK hd ε h) ≤
      (D0.tolerance hd ε h).χ * E₀ / 8 := by
  have hm : Mass hd Q ε h p x w η a univ := by
    by_cases hf : FreeSite g₀ x w
    · exact mass_of_square hd Q ε h p x w η a univ hs (hdense hf)
    · exact mass_empty hd Q ε h p x w η a _ (empty_of_closed hd Q ε h p x w hf)
  rw [first_order hd Q ε h p x w η a u z v θ hx hw]
  change optSignedSum hd Q ε h p x w η a u z v θ + _ ≤ _
  rw [signedSum_eq_cut]
  linarith only [mass_paid hd Q ε h p x w η a h3 univ hm u hu z hz v θ,
    square_paid hd Q ε h p x w η a hx hw h3 hs u hu z hz v θ,
    mul_nonneg (D0.tolerance_pos hd ε h).1.le (P4R.scoreE_nonneg hd Q ε h p x w η a)]

end Density

/-! ## Assembly at the positive endpoint -/

structure Regime {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Prop extends Active hd Q ε h p x where
  tube₂ : T2 hd ε h
  tube₃ : T3 hd ε h

def NeedsForecast {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Prop :=
  ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
    FreeSite (plan hd Q ε h).block.g x w ∧
    ∃ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S ∧
    ∃ a : D7.Cover (plan hd Q ε h) p x, Sparse hd Q ε h p x w η a

/-- These tests do not depend on the complex interpolation point or order draw. -/
def TimeTest : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, SiteSquare hd Q ε h p x w η a

def IssuerTest : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x → NeedsForecast hd Q ε h p x →
  ∀ w : Word d x.t, Good x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, IssueSquare hd Q ε h p x w η a

abbrev Bucket := ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t), Finset (CutOptComp hd Q ε h p x w)

def ErrorTest (s : Bucket) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, Sparse hd Q ε h p x w η a →
    Mass hd Q ε h p x w η a (s hd Q ε h p x w)

/-! ## Fixed-degree reductions

The weight at each degree is evaluated with the input monomial removed.
The degree parameter is total insertion degree. The two exceptional
families involving stretches or short rows start at degree two. -/

section Degrees
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "B₀" => (P4cx.budget hd ε h)
local notation "R₀" => (rate hd ε h)

def degreePrice (k : ℕ) := (2 * B₀) ^ k / 4

theorem degree_rate (k : ℕ) (hk : 0 < k) :
    r₀ ^ k * degreePrice hd ε h k ≤ R₀ * (1/2 : ℝ) ^ k := by
  have hr := rate_pos hd ε h
  cases k with
  | zero => omega
  | succ n =>
    calc
      _ = R₀ * (1/2) * (2 * R₀) ^ n := by
        unfold degreePrice rate
        rw [pow_succ, pow_succ]
        simp only [mul_pow]
        ring
      _ ≤ R₀ * (1/2) * (1/2 : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
        linarith only [rate_small hd ε h]
      _ = _ := by rw [pow_succ]; ring

theorem sum_cost {α : Type*} (s : Finset α) (degree : α → ℕ)
    (f : α → ℝ) {E : ℝ} (he : 0 ≤ E)
    (hp : ∀ γ ∈ s, 0 < degree γ)
    (hc : ∀ k : ℕ, 0 < k → ∑ γ ∈ s.filter (fun γ => degree γ = k), f γ ≤
      degreePrice hd ε h k * E) :
    ∑ γ ∈ s, r₀ ^ degree γ * f γ ≤ R₀ * E := by
  have ht := D0.tube_pos hd ε h
  refine P2cx.sum_degree s degree _ (mul_nonneg (rate_pos hd ε h).le he) hp fun k hk => ?_
  calc
    _ = r₀ ^ k * ∑ γ ∈ s.filter (fun γ => degree γ = k), f γ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]
    _ ≤ r₀ ^ k * (degreePrice hd ε h k * E) :=
      mul_le_mul_of_nonneg_left (hc k hk) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_right_comm R₀]
      exact mul_le_mul_of_nonneg_right (degree_rate hd ε h k hk) he

theorem sum_squares {α ι : Type*} [Fintype ι] (s : Finset α) (degree : α → ℕ)
    (c : ι → Finset α) (f : α → ℝ) {E : ℝ} (he : 0 ≤ E)
    (hsub : ∀ i, c i ⊆ s) (hp : ∀ γ ∈ s, 0 < degree γ)
    (hc : ∀ k : ℕ, 0 < k → ∑ i, (∑ γ ∈ (c i).filter (fun γ => degree γ = k), f γ) ^ 2 ≤
      degreePrice hd ε h k ^ 2 * E) :
    ∑ i, (∑ γ ∈ c i, r₀ ^ degree γ * f γ) ^ 2 ≤ R₀ ^ 2 * E := by
  let D := s.image degree
  let F := fun (k : ℕ) i => r₀ ^ k * ∑ γ ∈ (c i).filter (fun γ => degree γ = k), f γ
  have hd₁ : ∀ k ∈ D, 0 < k := by
    rintro _ hk
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hk
    exact hp γ hγ
  have ht := D0.tube_pos hd ε h
  have hb := P4cx.budget_pos hd ε h
  have hdeg (k) : 0 ≤ degreePrice hd ε h k := by unfold degreePrice; positivity
  have hF (i : ι) : (∑ γ ∈ c i, r₀ ^ degree γ * f γ) = ∑ k ∈ D, F k i := by
    refine Eq.trans (sum_fiberwise_of_maps_to (s := c i) (t := D) (g := degree)
      (fun γ hγ => mem_image_of_mem _ (hsub i hγ)) (fun γ => r₀ ^ degree γ * f γ)).symm ?_
    refine sum_congr rfl fun k _ => ?_
    unfold F
    rw [Finset.mul_sum]
    exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]
  have hcost : (∑ k ∈ D, r₀ ^ k * degreePrice hd ε h k) ≤ R₀ := by
    refine P2cx.sum_degree D id _ (rate_pos hd ε h).le hd₁ fun k hk => ?_
    rw [sum_filter]
    simp only [id_eq, sum_ite_eq']
    split
    · exact degree_rate hd ε h k hk
    · exact mul_nonneg (rate_pos hd ε h).le (by positivity)
  simp_rw [hF]
  have hmk := SCGen.minkowski_sum D F (fun k => r₀ ^ k * degreePrice hd ε h k * Real.sqrt E)
    (fun k _ => mul_nonneg (mul_nonneg (by positivity) (hdeg k)) (Real.sqrt_nonneg _))
    (fun k hk => by
      unfold F
      simp only [mul_pow, ← Finset.mul_sum, Real.sq_sqrt he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc k (hd₁ k hk)) (sq_nonneg _))
  rw [← sum_mul, mul_pow, Real.sq_sqrt he] at hmk
  exact hmk.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sum_nonneg fun k _ => mul_nonneg (by positivity) (hdeg k)) hcost 2) he)

end Degrees

section Components
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "r₀" => (D0.tube hd ε h)
local notation "P₀" => (degreePrice hd ε h)

def degree (γ : Γ) := degTotal (D8.uGrade γ.1.1.2)
local notation "k₀" => (degree hd Q ε h p x w)

def barePrice (γ : Γ) :=
  Real.exp (L₀).K.ν ^ D8.zGrade γ.1.1.2 *
    ‖cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) γ‖

def tilted (γ : Γ) :=
  barePrice hd Q ε h p x w η a γ *
    Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ))

lemma radial_eq (γ : Γ) :
    atRadius hd Q ε h p x w η a γ = r₀ ^ k₀ γ * barePrice hd Q ε h p x w η a γ :=
  mul_assoc _ _ _

lemma site_eq (γ : Γ) :
    sitePrice hd Q ε h p x w η a γ = r₀ ^ k₀ γ * tilted hd Q ε h p x w η a γ := by
  rw [sitePrice, radial_eq, mul_assoc, tilted]

def timeSlice (n : ℕ) (i : Fin (x.t+1)) :=
  ∑ γ ∈ (univ.filter (fun γ => i ∈ F₀ γ)).filter (fun γ => k₀ γ = n),
    tilted hd Q ε h p x w η a γ

def SiteDegrees : Prop :=
  ∀ n : ℕ, 0 < n → ∑ i, timeSlice hd Q ε h p x w η a n i ^ 2 ≤ P₀ n ^ 2 * E₀

def ErrorDegrees (s : Finset Γ) (l : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → ∑ γ ∈ s.filter (fun γ => k₀ γ = n), barePrice hd Q ε h p x w η a γ ≤
    P₀ n * E₀

theorem site_of_degrees (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hc : SiteDegrees hd Q ε h p x w η a) : SiteSquare hd Q ε h p x w η a := by
  simp only [SiteSquare, siteLoad, site_eq]
  exact sum_squares hd ε h univ k₀ (fun i => univ.filter (fun γ => i ∈ F₀ γ))
    (tilted hd Q ε h p x w η a) (P4R.scoreE_nonneg hd Q ε h p x w η a) (fun _ => subset_univ _)
    (fun γ _ => P2cx.positive_degree hd Q ε h p x w hx hw γ) hc

theorem mass_of_degrees (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (s : Finset Γ) (l : ℕ) (hp : ∀ γ ∈ s, l ≤ k₀ γ)
    (hc : ErrorDegrees hd Q ε h p x w η a s l) : Mass hd Q ε h p x w η a s := by
  simp only [Mass, radial_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_le_mass hd ε h)
    (P4R.scoreE_nonneg hd Q ε h p x w η a))
  refine sum_cost hd ε h s k₀ _ (P4R.scoreE_nonneg hd Q ε h p x w η a)
    (fun γ _ => P2cx.positive_degree hd Q ε h p x w hx hw γ) ?_
  intro n hn
  by_cases he : l ≤ n
  · exact hc n he
  · have hem : s.filter (fun γ => k₀ γ = n) = ∅ := by
      refine eq_empty_of_forall_notMem fun γ hγ => ?_
      exact he ((hp γ (mem_filter.mp hγ).1).trans_eq (mem_filter.mp hγ).2)
    rw [hem, sum_empty]
    have hb := P4cx.budget_pos hd ε h
    exact mul_nonneg (by unfold degreePrice; positivity) (P4R.scoreE_nonneg hd Q ε h p x w η a)

end Components

/-! ## Local estimates at a fixed terminal

For all nearby sites the established single-terminal sum suffices. In
the remaining estimate the terminal and the affected position are fixed
and separated. The row and column sums of the separation kernel are
independent of the horizon. -/

section Local
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "r₀" => (D0.tube hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "W₀" => (terminalWeight hd Q ε h p x w η)
local notation "M₀" => (fromTerminal hd Q ε h p x w η a)
local notation "Y₀" => (P21.Path.Index d x.t × Part d x.t)

theorem terminal_base (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome)
    (htube : r₀ * optDegBase hd ε h ≤ 1 / 2)
    (i : Fin (x.t+1)) (j : Fin x.t) :
    M₀ i j ≤ C_rPred hd ε h * r₀ * W₀ j := by
  let u : U3 := fun _ => (r₀ : ℂ)
  let z := (Real.exp (L₀).K.ν : ℂ)
  have hu : ∀ k, ‖u k‖ ≤ (L₀).K.ρu := by
    intro k
    rw [show u k = (r₀ : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (D0.tube_pos hd ε h).le]
    exact le_rfl
  have hz : ‖z‖ ≤ Real.exp (L₀).K.ν := by
    rw [show z = (Real.exp (L₀).K.ν : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  let slot : Y₀ → Fin d := fun b => b.2.recd.base.tslot
  let b₀ := optSeriesConst hd ε h * n16ASumConst hd ε h * r₀ * W₀ j
  calc
    _ ≤ ∑ _s : Fin d, b₀ := by
      unfold fromTerminal
      rw [← sum_fiberwise _ slot]
      refine sum_le_sum fun s _ => le_trans ?_
        (emptyPred_slot_sum_le hd Q ε h p x hr ht w hw η a hu hz htube j s)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
      intro b hb
      obtain ⟨hb,hs⟩ := mem_filter.mp hb
      obtain ⟨hb,hj⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hj,hs⟩
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, C_rPred]
      unfold b₀
      ring

theorem issue_kernel (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hc : (A * windowMass α) ^ 2 * (2 * (D0.envelope hd ε h + 1)) ≤ R₀ ^ 2)
    (hloc : ∀ i j, M₀ i j ≤ A * window α i j * W₀ j) :
    IssueSquare hd Q ε h p x w η a := by
  have hm : 0 ≤ A * windowMass α :=
    mul_nonneg hA (div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα.le))))
  let K := fun (i : Fin (x.t+1)) (j : Fin x.t) => A * window α i j
  have hk : ∀ i j, 0 ≤ K i j := fun _ _ => mul_nonneg hA (Real.exp_pos _).le
  have hrw (i) : ∑ j, K i j ≤ A * windowMass α := by
    unfold K
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (window_row _ hα i) hA
  have hcl (j) : ∑ i, K i j ≤ A * windowMass α := by
    unfold K
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (window_col _ hα j) hA
  have hs := Envelope.schur K W₀ hm hm hk (terminalWeight_nn hd Q ε h p x w η) hrw hcl
  unfold IssueSquare
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans ?_ (hs.trans ((mul_le_mul_of_nonneg_left
    (terminal_paid hd Q ε h p x w η a ht hw) (mul_nonneg hm hm)).trans ?_))
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ (issueLoad_nn hd Q ε h p x w η a _ _ _) ?_ _
    change radialIssue hd Q ε h p x w η a i.val ≤ _
    rw [radialIssue_sum hd Q ε h p x w η a hr i]
    exact sum_le_sum fun j _ => hloc i j
  · rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hc (P4R.scoreE_nonneg hd Q ε h p x w η a)

end Local

/-- A bound for the tail at a single pair of positions. The cutoff and
prefactor may depend on the model parameters. -/
def TerminalTails : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h → T3 hd ε h →
    D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2 ∧
    ∃ C α D : ℝ, 0 ≤ C ∧ 0 < α ∧ 0 ≤ D ∧
      (C * windowMass α) ^ 2 * (2 * (D0.envelope hd ε h + 1)) ≤ P4cx.budget hd ε h ^ 2 ∧
      C_rPred hd ε h ≤ C * Real.exp (-α * D) ∧
    ∀ {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d), Active hd Q ε h p x →
    NeedsForecast hd Q ε h p x →
    ∀ w : Word d x.t, Good x w →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (i : Fin (x.t+1)) (j : Fin x.t),
      D < |((↑i.val - ↑j.val : ℤ) : ℝ)| →
        fromTerminal hd Q ε h p x w η a i j ≤
          D0.tube hd ε h * C * window α i j * terminalWeight hd Q ε h p x w η j

theorem issuer_of_tails (hT : TerminalTails) : IssuerTest := by
  intro d m hd Q ε h p x hx hf w hw η hη a
  obtain ⟨htube,C,α,D,hC,hα,_,hb,hbase,htail⟩ := hT hd ε h hx.tube₂ hx.tube₃
  obtain ⟨b,_,_,hfb⟩ := hx.free
  have ht := room_of_free x b hfb
  have hr := D0.tube_pos hd ε h
  refine issue_kernel hd Q ε h p x w η a hx.ok.1 (by omega) hw.1 (mul_nonneg hr.le hC) hα ?_ ?_
  · rw [rate, mul_assoc _ C, mul_pow, mul_pow (D0.tube hd ε h) (P4cx.budget hd ε h), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  intro i j
  by_cases hdj : D < |((↑i.val - ↑j.val : ℤ) : ℝ)|
  · exact htail Q p x hx.toActive hf w hw η hη a i j hdj
  refine (terminal_base hd Q ε h p x w η a hx.ok.1 (by omega) hw.1 htube i j).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (terminalWeight_nn hd Q ε h p x w η j)
  rw [mul_comm (C_rPred hd ε h), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hbase.trans (mul_le_mul_of_nonneg_left ?_ hC)) hr.le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (not_lt.mp hdj) (neg_nonpos.mpr hα.le))

def TimeDegrees : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, SiteDegrees hd Q ε h p x w η a

def BucketDegrees (s : Bucket) (l : ℕ) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, Sparse hd Q ε h p x w η a →
    ErrorDegrees hd Q ε h p x w η a (s hd Q ε h p x w) l

def TerminalDegrees : Prop := BucketDegrees @n16EOptComps 1
def LinkDegrees : Prop := BucketDegrees @u4EOptComps 2
def ShortDegrees : Prop := BucketDegrees @shortOrMultiOptComps 2

theorem time_of_degrees (hc : TimeDegrees) : TimeTest := by
  intro d m hd Q ε h p x hx w hw hm hf η hη a
  exact site_of_degrees hd Q ε h p x w η a hx.ok hw (hc hd Q ε h p x hx w hw hm hf η hη a)

theorem terminal_of_degrees (hc : TerminalDegrees) : ErrorTest @n16EOptComps := by
  intro d m hd Q ε h p x hx w hw hm hf η hη a hs
  exact mass_of_degrees hd Q ε h p x w η a hx.ok hw _ 1
    (fun γ _ => P2cx.positive_degree hd Q ε h p x w hx.ok hw γ)
    (hc hd Q ε h p x hx w hw hm hf η hη a hs)

theorem links_of_degrees (hc : LinkDegrees) : ErrorTest @u4EOptComps := by
  intro d m hd Q ε h p x hx w hw hm hf η hη a hs
  exact mass_of_degrees hd Q ε h p x w η a hx.ok hw _ 2
    (fun _ hγ => u4EOptComps_degree_ge_two hd Q ε h p x hx.ok hw hγ)
    (hc hd Q ε h p x hx w hw hm hf η hη a hs)

theorem short_of_degrees (hc : ShortDegrees) : ErrorTest @shortOrMultiOptComps := by
  intro d m hd Q ε h p x hx w hw hm hf η hη a hs
  exact mass_of_degrees hd Q ε h p x w η a hx.ok hw _ 2
    (fun _ hγ => shortOrMultiOptComps_degree_ge_two hd Q ε h p x hx.ok hw hγ)
    (hc hd Q ε h p x hx w hw hm hf η hη a hs)

/-! ## An optional second forecast

Absolute summation need not be effective on short rows. The table below
can retain their signs. Its entries are functions of a slot prefix. A
single table must work for every hidden sample with the given view, and
only the discrepancy remaining after grouping by grade is paid in absolute
value. The empty table recovers the absolute estimate. -/

structure Table (d t : ℕ) where
  n : ℕ
  time : Fin n → Fin t
  slot : Fin n → Fin d
  value : Fin n → List (Fin d) → ℂ
  grade : Fin n → A3 × ℕ

namespace Table
open V2CX
variable {d t : ℕ} (T : Table d t)

def eval (u : U3) (z : ℂ) : Policy d :=
  Issue.policy T.time T.slot (Issue.liftVal T.value T.grade u z)

def onSlots (u : U3) (z : ℂ) (s : List (Fin d)) : Fin d → ℂ :=
  T.eval u z (s.map fun k => (Equiv.refl _, k))

lemma onSlots_map (u : U3) (z : ℂ) (l : List (Letter d)) :
    T.onSlots u z (l.map rawSlot) = T.eval u z l := by
  have he : ((l.map rawSlot).map fun k => (Equiv.refl _, k) : List (Letter d)).map rawSlot =
      l.map rawSlot := by rw [List.map_map]; exact List.map_id _
  funext i
  simp only [onSlots, eval, Issue.policy, he, List.length_map]

def termAt (w : Word d t) := Issue.term T.time T.slot T.value w

def factor (u : U3) (z : ℂ) (g : A3 × ℕ) := mon g.1 u * z ^ g.2

theorem eval_linear (u : U3) (z : ℂ) (w : Word d t) :
    linear (T.eval u z) w = (∑ b, factor u z (T.grade b) * T.termAt w b).re := by
  rw [eval, Issue.total]
  refine congrArg Complex.re (sum_congr rfl fun b _ => ?_)
  unfold termAt Issue.term Issue.coeff Issue.liftVal factor
  exact mul_left_comm _ _ _

end Table

theorem group_price {α β G : Type} [DecidableEq G] (s : Finset α) (t : Finset β)
    (f : α → G) (g : β → G) (v : α → ℂ) (V : β → ℂ)
    (M : G → ℂ) (B : G → ℝ) (hm : ∀ k, ‖M k‖ ≤ B k) :
    (∑ i ∈ s, M (f i) * v i).re - (∑ b ∈ t, M (g b) * V b).re ≤
    ∑ k ∈ s.image f ∪ t.image g, B k *
      ‖(∑ i ∈ s.filter (fun i => f i = k), v i) -
        (∑ b ∈ t.filter (fun b => g b = k), V b)‖ := by
  let U := s.image f ∪ t.image g
  have hs : ∀ i ∈ s, f i ∈ U := fun i hi => mem_union_left _ (mem_image_of_mem f hi)
  have ht : ∀ i ∈ t, g i ∈ U := fun i hi => mem_union_right _ (mem_image_of_mem g hi)
  rw [← sum_fiberwise_of_maps_to (g := f) hs, ← sum_fiberwise_of_maps_to (g := g) ht,
    ← Complex.sub_re, ← sum_sub_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
  have h₁ : (∑ i ∈ s.filter (fun i => f i = k), M (f i) * v i) =
      M k * ∑ i ∈ s.filter (fun i => f i = k), v i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have h₂ : (∑ b ∈ t.filter (fun b => g b = k), M (g b) * V b) =
      M k * ∑ b ∈ t.filter (fun b => g b = k), V b := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  rw [h₁, h₂, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)

section Signed
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (T : Table d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "r₀" => (D0.tube hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "s₀" => (shortOrMultiOptComps hd Q ε h p x w)
local notation "b₀" => (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t))
local notation "g₀" => (V2CX.Issue.grades hd Q ε h p x w)

def gradePrice (k : A3 × ℕ) := r₀ ^ degTotal k.1 * Real.exp (L₀).K.ν ^ k.2

def discrepancy : ℝ :=
  ∑ k ∈ (s₀).image g₀ ∪ univ.image T.grade, gradePrice hd Q ε h k *
    ‖(∑ γ ∈ (s₀).filter (fun γ => g₀ γ = k), b₀ γ) -
      (∑ b ∈ univ.filter (fun b => T.grade b = k), T.termAt w b)‖

def tableLoads (j : ℕ) :=
  ∑ b ∈ univ.filter (fun b => (T.time b).val = j), gradePrice hd Q ε h (T.grade b) *
    ‖V2CX.Issue.coeff T.time T.value w b‖

def TableSquare : Prop :=
  ∑ j ∈ range x.t, tableLoads hd Q ε h x w T j ^ 2 ≤ R₀ ^ 2 * E₀

variable (u : U3) (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
include hu hz

lemma factor_le (k : A3 × ℕ) : ‖Table.factor u z k‖ ≤ gradePrice hd Q ε h k := by
  rw [Table.factor, norm_mul, norm_pow]
  have ht := D0.tube_pos hd ε h
  exact mul_le_mul (P2cx.mon_le hd ε h u hu _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (by positivity) (by positivity)

theorem table_variation (ht : TableSquare hd Q ε h p x w η a T) :
    variation (T.eval u z) w ≤ R₀ ^ 2 * E₀ := by
  refine le_trans (sum_le_sum fun j hj => pow_le_pow_left₀
    (sum_nonneg fun _ _ => norm_nonneg _) ?_ 2) ht
  let i : Fin x.t := ⟨j,mem_range.mp hj⟩
  have he : univ.filter (fun b => (T.time b).val = j) =
      univ.filter (fun b => T.time b = i) := by ext b; simp [Fin.ext_iff,i]
  rw [tableLoads, he, ← sum_fiberwise _ T.slot]
  refine sum_le_sum fun s _ => ?_
  rw [Table.eval, V2CX.Issue.branch T.time T.slot _ w i]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  change ‖Table.factor u z (T.grade b) * V2CX.Issue.coeff T.time T.value w b‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (factor_le hd Q ε h u hu z hz _) (norm_nonneg _)

theorem short_signed (h₃ : T3 hd ε h)
    (ht : discrepancy hd Q ε h p x w η a T ≤ massRate hd ε h * E₀)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ γ ∈ s₀, cutOptW hd Q ε h p x w η a u z v θ γ).re ≤
      linear (T.eval u z) w + (τ₀).χ * E₀ / 64 := by
  have hf (γ : Γ) :
      cutOptW hd Q ε h p x w η a u z v θ γ = Table.factor u z (g₀ γ) * b₀ γ := by
    rw [order_free]
    exact component_factor hd Q ε h p x w γ η a u z 0 (firstOrder Q x.t)
  simp_rw [hf, Table.eval_linear]
  rw [add_comm, ← sub_le_iff_le_add]
  refine (group_price s₀ univ g₀ T.grade b₀ (T.termAt w) (Table.factor u z)
    (gradePrice hd Q ε h) (factor_le hd Q ε h u hu z hz)).trans (ht.trans ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (rate_mass hd ε h h₃) (P4R.scoreE_nonneg hd Q ε h p x w η a)

end Signed

section Joint
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "A₀" => (D7.Cover L₀ p x)

def combined (q : V₀) (a : A₀) (u : U3) (z v : ℂ) (T : Table d x.t) :=
  offers hd Q ε h p x q a u z v + T.onSlots u z

lemma combined_map (q : V₀) (a : A₀) (u : U3) (z v : ℂ) (T : Table d x.t)
    (l : List (Letter d)) :
    combined hd Q ε h p x q a u z v T (l.map rawSlot) =
      (rPred hd Q ε h p x q a u z v + T.eval u z) l := by
  rw [combined, Pi.add_apply, Pi.add_apply, offers_map, Table.onSlots_map]

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (T : Table d x.t)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "J₀" => (combined hd Q ε h p x q₀ a)

theorem joint_changes (hr : 1 ≤ p.R)
    (hi : IssueSquare hd Q ε h p x w η a) (ht : TableSquare hd Q ε h p x w η a T)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) : changes (P3.condPot x.t (gain (J₀ u z v T))) w ≤
      allowance hd Q ε h p x (euStatic hd Q ε h p x) q₀ a w := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hrp := (variation_le_issues hd Q ε h p x w η a u z hr v).trans
    (issue_le hd Q ε h p x w η a hi u hu z hz)
  have htp := table_variation hd Q ε h p x w η a T u hu z hz ht
  refine (gain_changes hd _ _ (combined_map hd Q ε h p x q₀ a u z v T) w).trans ?_
  change _ ≤ (τ₀).ξ * E₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_variation_pair hd ε h) he)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((variation_add_le _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith only [hrp, htp]

theorem joint_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : T3 hd ε h)
    (hi : IssueSquare hd Q ε h p x w η a) (hs : SiteSquare hd Q ε h p x w η a)
    (hn : Mass hd Q ε h p x w η a (n16EOptComps hd Q ε h p x w))
    (hl : Mass hd Q ε h p x w η a (u4EOptComps hd Q ε h p x w))
    (hc : discrepancy hd Q ε h p x w η a T ≤ massRate hd ε h * E₀)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ C : Connected.Piece (Site' x),
        Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val).re +
      SCCube.b20C δ₀ * timeQS hd Q ε h p x w η a u z v θ δ₀ +
        P3.ext (gain (J₀ u z v T)) x.t [] ≤
      gain (J₀ u z v T) ((wordToList w).map rawSlot) + (τ₀).χ * E₀ / 8 := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hpred := scalar_paid hd Q ε h p x w η a u z hx hw v θ
    ((issue_le hd Q ε h p x w η a hi u hu z hz).trans
      (mul_le_mul_of_nonneg_right (rate_issue hd ε h h3) he))
  have herr := fun s hmass => mass_paid hd Q ε h p x w η a h3 s hmass u hu z hz v θ
  rw [first_order hd Q ε h p x w η a u z v θ hx hw, ext_gain hd,
    show gain (J₀ u z v T) [] = 0 from rfl, add_zero]
  change optSignedSum hd Q ε h p x w η a u z v θ + _ ≤ _
  rw [signedSum_partition_four, gain_linear _ _ (combined_map hd Q ε h p x q₀ a u z v T) w,
    linear_add]
  linarith only [hpred, herr _ hn, herr _ hl,
    short_signed hd Q ε h p x w η a T u hu z hz h3 hc v θ,
    square_paid hd Q ε h p x w η a hx hw h3 hs u hu z hz v θ,
    mul_nonneg (D0.tolerance_pos hd ε h).1.le he]

end Joint

/-- One common slot table on each view and cover. All numerical
corrections that cannot use this information are included in the
absolute discrepancy. -/
def ShortTable : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x → NeedsForecast hd Q ε h p x →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Table d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let T := f (Score.view hd Q ε h p x η) a
    (∀ w : Word d x.t, Good x w → TableSquare hd Q ε h p x w η a T) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      discrepancy hd Q ε h p x w η a T ≤ massRate hd ε h * scoreE hd Q ε h p x w η a

theorem of_tables (htime : TimeTest) (hissue : IssuerTest)
    (hn16 : ErrorTest @n16EOptComps) (hu4 : ErrorTest @u4EOptComps)
    (hshort : ShortTable) : P3aDSt := by
  intro d m hd Q ε h p x h₂ h₃ hx _ hn _ u _ hu z _ hz v _
  have H (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
      (hf : FreeSite (plan hd Q ε h).block.g x w) : Regime hd Q ε h p x :=
    ⟨⟨hx, hn, w, hw, hm, hf⟩, h₂, h₃⟩
  have ht (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
      (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
      (a : D7.Cover (plan hd Q ε h) p x) : SiteSquare hd Q ε h p x w η a := by
    by_cases hf : FreeSite (plan hd Q ε h).block.g x w
    · exact htime hd Q ε h p x (H w hw hm hf) w hw hm hf η hη a
    · exact square_of_closed hd Q ε h p x w η a hf
  by_cases hneed : NeedsForecast hd Q ε h p x
  · obtain ⟨b,hb,hmb,hfb,_⟩ := id hneed
    have hreg := H b hb hmb hfb
    have hi := hissue hd Q ε h p x hreg hneed
    obtain ⟨f,hf⟩ := hshort hd Q ε h p x hreg hneed
    refine ⟨fun q a => gain (combined hd Q ε h p x q a u z v (f q a)), fun η hη a w hw =>
      joint_changes hd Q ε h p x w η a _ hx.1 (hi w hw η hη a)
        ((hf η hη a).1 w hw) u hu z hz v, ?_⟩
    intro w hw hm η hη a θ
    have hs := ht w hw hm η hη a
    have herr (s : Bucket) (he : ErrorTest @s) :
        Mass hd Q ε h p x w η a (s hd Q ε h p x w) := by
      by_cases hf : FreeSite (plan hd Q ε h).block.g x w
      · by_cases hsp : Sparse hd Q ε h p x w η a
        · exact he hd Q ε h p x hreg w hw hm hf η hη a hsp
        · exact mass_of_square hd Q ε h p x w η a _ hs hsp
      · exact mass_empty hd Q ε h p x w η a _ (eq_empty_of_forall_notMem fun γ _ => hf (free_of_component hd Q ε h p x w γ))
    exact joint_paid hd Q ε h p x w η a _ hx hw h₃
      (hi w ⟨x.P.sdl_bareLive_of_live w hw,hm⟩ η hη a) hs
      (herr _ hn16) (herr _ hu4) ((hf η hη a).2 w hw hm) u hu z hz v θ
  · refine ⟨fun _ _ _ => 0, ?_, ?_⟩
    · intro η _ a b _
      rw [changes_zero]
      exact mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le (P4R.scoreE_nonneg hd Q ε h p x b η a)
    · intro w hw hm η hη a θ
      rw [ext_zero, add_zero, zero_add]
      exact zero_paid hd Q ε h p x w η a hx hw h₃ (ht w hw hm η hη a)
        (fun hf hsp => hneed ⟨w,hw,hm,hf,η,hη,a,hsp⟩) u hu z hz v θ

def emptyTable {d t : ℕ} : Table d t :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem empty_discrepancy {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ)
    (h : 0 < ε) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    discrepancy hd Q ε h p x w η a emptyTable ≤
      ∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, atRadius hd Q ε h p x w η a γ := by
  let s := shortOrMultiOptComps hd Q ε h p x w
  let g := V2CX.Issue.grades hd Q ε h p x w
  have hγ : ∀ γ ∈ s, g γ ∈ s.image g := fun γ hγ => mem_image_of_mem g hγ
  have ht := D0.tube_pos hd ε h
  have hem : (univ : Finset (Fin (emptyTable (d := d) (t := x.t)).n)) = ∅ :=
    eq_empty_of_forall_notMem (fun b _ => Fin.elim0 b)
  rw [discrepancy, hem, image_empty, union_empty, ← sum_fiberwise_of_maps_to (g := g) hγ]
  refine sum_le_sum fun k _ => ?_
  rw [filter_empty, sum_empty, sub_zero]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold gradePrice; positivity)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun γ hγ => ?_
  rw [← (mem_filter.mp hγ).2]
  exact le_rfl

theorem table_of_absolute (ht : TimeTest) (hc : ErrorTest @shortOrMultiOptComps) :
    ShortTable := by
  intro d m hd Q ε h p x hx _
  refine ⟨fun _ _ => emptyTable, fun η hη a => ⟨?_, ?_⟩⟩
  · intro w _
    have he := mul_nonneg (sq_nonneg (rate hd ε h)) (P4R.scoreE_nonneg hd Q ε h p x w η a)
    have hem : (univ : Finset (Fin (emptyTable (d := d) (t := x.t)).n)) = ∅ :=
      eq_empty_of_forall_notMem (fun b _ => Fin.elim0 b)
    simpa [TableSquare, tableLoads, hem] using he
  · intro w hw hm
    refine (empty_discrepancy hd Q ε h p x w η a).trans ?_
    by_cases hf : FreeSite (plan hd Q ε h).block.g x w
    · by_cases hsp : Sparse hd Q ε h p x w η a
      · exact hc hd Q ε h p x hx w hw hm hf η hη a hsp
      · exact mass_of_square hd Q ε h p x w η a _ (ht hd Q ε h p x hx w hw hm hf η hη a) hsp
    · exact mass_empty hd Q ε h p x w η a _
        (eq_empty_of_forall_notMem fun γ _ => hf (free_of_component hd Q ε h p x w γ))

/-! ## Separating scalar intervals from cycles

The two matrix bounds are row and column sums for transporting the
scalar terminal prices. The other term can use the unnormalized
near-cycle count Z directly, at the same fixed insertion degree. -/

section Profiles
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "W₀" => (terminalWeight hd Q ε h p x w η)
local notation "P₀" => (degreePrice hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "Z₀" => (Probe2A5.zWord x.P (D0.path hd ε) w)
local notation "M₀" => (timeSlice hd Q ε h p x w η a)

def Profile (n : ℕ) : Prop :=
  ∃ (K : Fin (x.t+1) → Fin x.t → ℝ) (C : Fin (x.t+1) → ℝ) (A B : ℝ),
    0 ≤ A ∧ 0 ≤ B ∧ (∀ i j, 0 ≤ K i j) ∧
    (∀ i, ∑ j, K i j ≤ A) ∧ (∀ j, ∑ i, K i j ≤ B) ∧
    A * B * (2 * (D0.envelope hd ε h + 1)) ≤ (P₀ n / 2) ^ 2 ∧
    (∑ i, C i ^ 2) ≤ (P₀ n / 2) ^ 2 * Z₀ ∧
    ∀ i, M₀ n i ≤ (∑ j, K i j * W₀ j) + C i

theorem degrees_of_profile (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hp : ∀ n, 0 < n → Profile hd Q ε h p x w η a n) :
    SiteDegrees hd Q ε h p x w η a := by
  intro n hn
  obtain ⟨K,C,A,B,hA,hB,hK,hr,hc,hb,hZ,hl⟩ := hp n hn
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hW := terminal_paid hd Q ε h p x w η a ht (x.P.sdl_bareLive_of_live w hw)
  have hS := Envelope.schur K W₀ hA hB hK (terminalWeight_nn hd Q ε h p x w η) hr hc
  have hsc : ∑ i, (∑ j, K i j * W₀ j) ^ 2 ≤ (P₀ n / 2) ^ 2 * E₀ := by
    refine hS.trans ((mul_le_mul_of_nonneg_left hW (mul_nonneg hA hB)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb he
  have hcy : ∑ i, C i ^ 2 ≤ (P₀ n / 2) ^ 2 * E₀ :=
    hZ.trans (mul_le_mul_of_nonneg_left
      (altAgyR2.zWord_le_scoreB26 hd Q ε h p x w η a) (sq_nonneg _))
  calc
    _ ≤ ∑ i, (2 * (∑ j, K i j * W₀ j) ^ 2 + 2 * C i ^ 2) := by
      refine sum_le_sum fun i _ => (pow_le_pow_left₀ ?_ (hl i) 2).trans ?_
      · exact sum_nonneg fun γ _ => by unfold tilted barePrice; positivity
      · nlinarith only [sq_nonneg ((∑ j, K i j * W₀ j) - C i)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hsc,hcy]

end Profiles

def TimeProfiles : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (n : ℕ), 0 < n → Profile hd Q ε h p x w η a n

theorem time_of_profiles (hp : TimeProfiles) : TimeDegrees := by
  intro d m hd Q ε h p x hx w hw hm hf η hη a
  have := room_of_free x w hf
  exact degrees_of_profile hd Q ε h p x w η a (by omega) hw
    (hp hd Q ε h p x hx w hw hm hf η hη a)

theorem of_endpoints (htime : TimeTest) (hissue : IssuerTest)
    (hn16 : ErrorTest @n16EOptComps) (hu4 : ErrorTest @u4EOptComps)
    (hshort : ErrorTest @shortOrMultiOptComps) : P3aDSt :=
  of_tables htime hissue hn16 hu4 (table_of_absolute htime hshort)

/-! ## Charging the two higher-degree families at the reference activity

This route pays all phase- and cube-dependent entries in absolute
value. It needs no convention about the hidden sample beyond the
independent-set condition in the statement. -/

section Heavy
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "H₀" => (V2CX.beforeShrink hd Q ε h p x w η a)
local notation "Z₀" => (Probe2A5.zWord x.P (D0.path hd ε) w)
local notation "λ₀" => (D0.tube hd ε h / Exists.choose (D0.activity hd ε h))

def heavy : Finset Γ :=
  shortOrMultiOptComps hd Q ε h p x w ∪ u4EOptComps hd Q ε h p x w

theorem heavy_mass (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hc : ∑ γ ∈ heavy hd Q ε h p x w, H₀ γ ≤ Z₀)
    (s : Finset Γ) (hs : s ⊆ heavy hd Q ε h p x w) :
    Mass hd Q ε h p x w η a s := by
  have hnn (γ) : 0 ≤ H₀ γ := by
    have := (D0.activity hd ε h).choose_spec.1
    unfold V2CX.beforeShrink
    positivity
  have hb := (sum_le_sum_of_subset_of_nonneg (f := H₀) hs (fun γ _ _ => hnn γ)).trans
    (hc.trans (altAgyR2.zWord_le_scoreB26 hd Q ε h p x w η a))
  unfold Mass
  calc
    _ ≤ ∑ γ ∈ s, λ₀ ^ 2 * H₀ γ := by
      refine sum_le_sum fun γ hγ => ?_
      have hm := mem_union.mp (hs hγ)
      have he : V2CX.retained hd Q ε h p x w γ = 2 := if_pos hm
      have hp := V2CX.shrink_price hd Q ε h p x w η a hx hw γ
      rw [V2CX.shrink, he] at hp
      exact hp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (ratio_le_mass hd ε h)
          (P4R.scoreE_nonneg hd Q ε h p x w η a))

end Heavy

def ReferenceCycles : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    FreeSite (plan hd Q ε h).block.g x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, Sparse hd Q ε h p x w η a →
    ∑ γ ∈ heavy hd Q ε h p x w, V2CX.beforeShrink hd Q ε h p x w η a γ ≤
      Probe2A5.zWord x.P (D0.path hd ε) w

theorem higher_of_cycles (hc : ReferenceCycles) :
    ErrorTest @u4EOptComps ∧ ErrorTest @shortOrMultiOptComps := by
  constructor
  · intro d m hd Q ε h p x hx w hw hm hf η hη a hs
    exact heavy_mass hd Q ε h p x w η a hx.ok hw (hc hd Q ε h p x hx w hw hm hf η hη a hs)
      _ (fun _ hγ => mem_union.mpr (Or.inr hγ))
  · intro d m hd Q ε h p x hx w hw hm hf η hη a hs
    exact heavy_mass hd Q ε h p x w η a hx.ok hw (hc hd Q ε h p x hx w hw hm hf η hη a hs)
      _ (fun _ hγ => mem_union.mpr (Or.inl hγ))

theorem of_cycles (ht : TimeTest) (hi : IssuerTest) (hn : ErrorTest @n16EOptComps)
    (hc : ReferenceCycles) : P3aDSt :=
  of_endpoints ht hi hn (higher_of_cycles hc).1 (higher_of_cycles hc).2

theorem of_degrees (ht : TimeDegrees) (hi : TerminalTails) (hn : TerminalDegrees)
    (hl : LinkDegrees) (hc : ShortDegrees) : P3aDSt :=
  of_endpoints (time_of_degrees ht) (issuer_of_tails hi) (terminal_of_degrees hn)
    (links_of_degrees hl) (short_of_degrees hc)

end TimeCX

/-- Conditional assembly for the frozen time-site goal. -/
theorem TimeCX.of_five (ht : TimeCX.TimeDegrees) (hi : TimeCX.TerminalTails)
    (hn : TimeCX.TerminalDegrees) (hl : TimeCX.LinkDegrees) (hc : TimeCX.ShortTable) : P3aDSt :=
  TimeCX.of_tables (TimeCX.time_of_degrees ht) (TimeCX.issuer_of_tails hi)
    (TimeCX.terminal_of_degrees hn) (TimeCX.links_of_degrees hl) hc

end CritFPTAS.CA1V2J.P16.P16K2Skeptic
end
