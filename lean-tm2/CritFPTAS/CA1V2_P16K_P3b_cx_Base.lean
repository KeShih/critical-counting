import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P16_alt_agy_P1a
import CritFPTAS.CA1V2_P16K_P1_Peel
import CritFPTAS.CA1V2_P16_core_Decomp
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.CA1V2_P16K_P4
import CritFPTAS.CA1V2_P16_alt_agy_W2Factor

/-!
# P16K, the unmarked component sum

The main module reduces the frozen estimate to two coefficient sums,
`TimeSlices` and `ReaderSlices`. The proof removes the permanent-site price and
quadrature and retains the exact stopped rows. It does not establish those sums.

A reading link tests for nonzero mass. Additional deliveries can have nonzero mass
at a root whose stopping probability is already one. Such a link survives in
`LinkConnected` even though the corresponding weights still factor.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy Classical
open private unitStoppedRows_eq_listProd scalar_append matrixRows_perm darts_perm
  from CritFPTAS.CA1V2_P16_alt_agy_W2_Sites
open private thTail_eq_zero_of_one_le from CritFPTAS.SCShortN_s4_fourier_tail

set_option maxHeartbeats 280000
set_option maxRecDepth 2048
set_option pp.proofs false
set_option autoImplicit false

namespace P3bcx

section Threshold
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
theorem th_ok : SCShort.ThDensOK (L₀).block.thDens := by
  obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, _, _, _⟩ :=
    ConcreteCA1.L.K2TrueAt_ok hd (D0.early_pos hd h)
  exact ⟨h₁, h₂, h₃, h₄⟩

end Threshold

/-! ## Permanent marks and the intrinsic degree -/

section Rate

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "G₀" => (altOpusPI.Γ_PI hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))

def scale : ℝ := altNamed.stageUnit d * G₀

theorem scale_pos : 0 < scale hd ε h :=
  mul_pos (zero_lt_one.trans_le altOpusPI.one_le_stageUnit)
    (zero_lt_one.trans_le (altOpusPI.one_le_Γ_PI hd ε h))

/-- The reference denominator already contains the entire non-stage price. -/
theorem scale_budget :
    r₀ * scale hd ε h ≤ 1 / 256 ∧ r₀ * scale hd ε h ≤ (τ₀).ρ / 4 := by
  have hg := zero_lt_one.trans_le (altOpusPI.one_le_Γ_PI hd ε h)
  have hr : a₀ ≤ min (D0.small hd ε) (min (τ₀).q (τ₀).ρ) / (2 * G₀) :=
    activity_le_reference hd ε h
  have hρ := ((le_div_iff₀ (by positivity : 0 < 2 * G₀)).mp hr).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hb : r₀ * scale hd ε h ≤ a₀ / 2 * G₀ := by
    rw [scale, ← mul_assoc, mul_comm r₀]
    exact mul_le_mul_of_nonneg_right (altOpusPI.stage_tube hd ε h) hg.le
  exact ⟨hb.trans (by linarith only [altOpusPI.act_mul_Γ_PI hd ε h]),
    hb.trans (by linarith only [hρ])⟩

def tick : ℝ := max (1 / (4 * B₀)) (1 / 256)

theorem tick_pos : 0 < tick hd ε h :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 256) (le_max_right _ _)

theorem tick_le : tick hd ε h ≤ 1 / 4 := by
  refine max_le (one_div_le_one_div_of_le (by norm_num) ?_) (by norm_num)
  linarith only [D0.base0_ge hd ε h]

/-- Uniform payment including permanent marks. The proof makes no comparison of
`B₀ * ρ` with one and leaves two powers of two per degree for summation. -/
theorem mon_price (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (g : A3) (k : ℕ)
    (hk : k ≤ Copies.order g) :
    ‖mon g u‖ * altCore.cperm hd ε h ^ k * scale hd ε h ^ Copies.order g ≤
      tick hd ε h ^ Copies.order g := by
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hp := scale_pos hd ε h
  have ht := D0.tube_pos hd ε h
  have hc := altCore.cperm_pos hd ε h
  have hpay := altAgy.pay_degree_full (δ := g) ht hp le_rfl (scale_budget hd ε h).2 hu hk
  have hk' : (τ₀).ρ / 4 * altCore.cperm hd ε h ≤ tick hd ε h := by
    refine le_trans (le_of_eq ?_) (le_max_left (1/(4 * B₀)) (1/256))
    unfold altCore.cperm
    field_simp
  have hn' : r₀ * scale hd ε h ≤ tick hd ε h :=
    (scale_budget hd ε h).1.trans (le_max_right _ _)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hpay (pow_nonneg hc.le k)).trans ?_
  rw [mul_right_comm, ← mul_pow]
  calc
    _ ≤ tick hd ε h ^ k * tick hd ε h ^ (Copies.order g - k) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hk' _) (pow_le_pow_left₀ (by positivity) hn' _)
        (by positivity) (pow_nonneg (tick_pos hd ε h).le k)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]

end Rate

section Support

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "atC" => (fun γ : Γ₀ => List.get C₀ (Subtype.val γ))

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- Every change needs a root whose delivered mass reaches the lower end
of the threshold support. -/
def Fed (c : List (Part d x.t)) : Prop :=
  ∀ e ∈ P7.ordered x c, e.2.1.term = .z4 →
    P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e ∧
      ∃ q ∈ D8.roots L₀ x (P7.ask x w hd e),
        (1 / 2 : ℝ) ≤ P8.mass L₀ x (P7.ask x w hd e) (P7.deliveries x w c) q

theorem fed_of_nonzero {c : List (Part d x.t)}
    (hn : unitStoppedRows L₀ p x w c hd η v ≠ 0) :
    Fed hd Q ε h p x w η c := by
  intro e he hez
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
  unfold unitStoppedRows at hn
  obtain ⟨hf, hp⟩ := mul_ne_zero_iff.mp hn
  have ha : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
      ((P7.ordered x c).get j) := by
    by_contra hna
    have hfix := prod_ne_zero_iff.mp hf j (mem_univ _)
    apply hfix
    unfold unitFixedRow
    split
    · rfl
    · rw [if_pos hez, if_neg hna, mul_zero]
  refine ⟨ha, ?_⟩
  have hsum := prod_ne_zero_iff.mp hp j (mem_filter.mpr ⟨mem_univ _, ha⟩)
  by_contra hmiss
  apply hsum
  refine sum_eq_zero fun B hB => ?_
  by_cases he : B = ∅
  · subst B
    rw [altAgyR2.unitChange_empty_eq_zero hd Q ε h p x η _ v, mul_zero]
  · obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr he
    have hr := mem_powerset.mp hB hq
    have hzero : D8.stoppedProb L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B = 0 := by
      by_contra hne
      have hm := (P8.mask_iff L₀ x _ _ B (th_ok hd Q ε h) hne q hr).mp hq
      exact hmiss ⟨q, hr, by simpa only [P8.threshold, hq, if_true, P7.reader] using hm⟩
    rw [hzero, Complex.ofReal_zero, zero_mul]

/-- For a contributing placement the dart part of an overlap link is redundant. -/
theorem darts_split {c l r : List (Part d x.t)} (hp : c.Perm (l ++ r))
    (hn : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup) :
    Disjoint (matDarts x l) (matDarts x r) := by
  have hnd := (darts_perm x (matrixRows_perm x hp)).nodup_iff.mp hn
  rw [darts_matrixRows_append, List.nodup_append] at hnd
  exact disjoint_left.mpr fun q hq hq' =>
    hnd.2.2 _ (List.mem_toFinset.mp hq) _ (List.mem_toFinset.mp hq') rfl

theorem no_read {b c : List (Part d x.t)} (hf : z4Free b) :
    ¬ Reads hd Q ε h x w b c := by
  rintro ⟨e, he, hez, _⟩
  obtain ⟨I, hI, hq⟩ := List.mem_flatMap.mp he
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
  exact hf I hI q hq' hez

theorem sites_connected (γ : Γ₀) (hf : z4Free (atC γ))
    (hn : (P7.Matrix.darts x (P7.matrixRows x (atC γ))).Nodup) :
    W2.SitesConnected L₀ (atC γ) := by
  refine ⟨γ.2.1, fun sel hsep => ?_⟩
  have hp := W2.perm_filter_append_not (atC γ) sel
  by_contra! hh
  have hdj := (disjoint_footprint'_iff L₀ x _ _).mpr ⟨hsep, darts_split x hp hn⟩
  rcases γ.2.2.2 _ _ hp hh.1 hh.2 with hlink | hlink | hlink
  · exact hlink hdj
  · exact no_read hd Q ε h x w (fun I hI => hf I (List.mem_filter.mp hI).1) hlink
  · exact no_read hd Q ε h x w (fun I hI => hf I (List.mem_filter.mp hI).1) hlink

def degree (γ : Γ₀) : ℕ := Copies.order (D8.uGrade (atC γ))

theorem degree_pos (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ₀) :
    0 < degree hd Q ε h p x w γ := by
  have hn := P16.degree_ne_zero hd Q ε h p x hx hw (List.get_mem _ γ.1) γ.2.1
  let g := D8.uGrade (atC γ)
  change g ≠ 0 at hn
  change 0 < g.1 + g.2.1 + g.2.2
  by_contra hle
  exact hn (Prod.ext (show g.1 = 0 by omega) (Prod.ext (show g.2.1 = 0 by omega)
    (show g.2.2 = 0 by omega)))

/-- The support used for the two remaining estimates. No singleton at a free
time is allowed. We do not assume that all nonempty owner lists are singletons. -/
def liveSet : Finset Γ₀ := univ.filter fun γ =>
  singlesC hd Q ε h p x w γ = ∅ ∧
  (P7.Matrix.darts x (P7.matrixRows x (atC γ))).Nodup ∧
  (Fibre.quiet x (atC γ) ≠ true ∨ ¬ Fibre.unmarked L₀ p (atC γ)) ∧
  Fed hd Q ε h p x w η (atC γ)

theorem mem_liveSet (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ₀)
    (hs : singlesC hd Q ε h p x w γ = ∅)
    (hn : Fibre.raw hd Q ε h p x w η a u z v θ γ.1 ≠ 0) :
    γ ∈ liveSet hd Q ε h p x w η := by
  have he := hn
  rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw] at he
  unfold rawExact at he
  refine mem_filter.mpr ⟨mem_univ _, hs, ?_, ?_, fed_of_nonzero hd Q ε h p x w η v ?_⟩
  · by_contra hnd
    rw [if_neg hnd] at he
    simp at he
  · by_contra! hbad
    exact hn (quiet_z4_raw_zero hd Q ε h p x w η a u z v θ hx hw γ.1 hbad.1 fun hz =>
      γ.2.2.1 ((isOpt_iff L₀ p x _).mpr ⟨hbad.1, hbad.2, hz⟩))
  · intro hh
    rw [hh] at he
    simp at he

/-- The coefficient with the monomial, permanent price and quadrature removed.
The exact row and replay products, in particular all stop probabilities, are retained. -/
def coeff (γ : Γ₀) : ℝ :=
  Real.exp ((D8.zGrade (atC γ) : ℝ) * D0.tube hd ε h) *
    ‖P16.core hd Q ε h p x η a 1 1 v w γ.1‖ *
    Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
    2 ^ (dts hd Q ε h p x w γ.1).card

theorem coeff_nonneg (γ : Γ₀) : 0 ≤ coeff hd Q ε h p x w η a v γ := by
  unfold coeff
  positivity

def rate : ℝ := tick hd ε h / scale hd ε h

theorem rate_pos : 0 < rate hd ε h := div_pos (tick_pos hd ε h) (scale_pos hd ε h)

local notation "r₀" => (rate hd ε h)
local notation "N₀" => (degree hd Q ε h p x w)
local notation "A₀" => (coeff hd Q ε h p x w η a v)
local notation "c₀" => (altCore.cperm hd ε h)

private lemma price_ineq {M Z C U E F P R T : ℝ} (hm : M * P ≤ R)
    (hz : Z ≤ T) (hu : U ≤ 1) (hz0 : 0 ≤ Z) (hc : 0 ≤ C) (hu0 : 0 ≤ U)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hr : 0 ≤ R) (ht : 0 ≤ T) :
    M * Z * C * U * E * F * P ≤ R * (T * C * E * F) := by
  calc
    _ = M * P * (Z * C * E * F) * U := by ring
    _ ≤ R * (T * C * E * F) * 1 := by
      refine mul_le_mul ?_ hu hu0 (mul_nonneg hr (mul_nonneg (mul_nonneg (mul_nonneg ht hc) he) hf))
      exact mul_le_mul hm (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz hc) he) hf)
        (mul_nonneg (mul_nonneg (mul_nonneg hz0 hc) he) hf) hr
    _ = _ := mul_one _

theorem paid (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (γ : Γ₀) :
    WC hd Q ε h p x w η a u z v θ γ * c₀ ^ (sigC hd Q ε h p x w γ).card ≤
      r₀ ^ N₀ γ * A₀ γ := by
  let g := D8.uGrade (atC γ)
  let k := (sigC hd Q ε h p x w γ).card
  have hk : k ≤ Copies.order g := by
    have hm := Copies.marked_degree hd Q ε h p x w hx (x.P.sdl_bareLive_of_live w hw) γ.1
    dsimp only [k, sigC, g, Copies.order]
    omega
  have hm : ‖mon g u‖ * c₀ ^ k ≤ r₀ ^ N₀ γ := by
    rw [rate, div_pow, le_div_iff₀ (pow_pos (scale_pos hd ε h) _)]
    exact mon_price hd ε h u hu g k hk
  have hz' : ‖z‖ ^ D8.zGrade (atC γ) ≤
      Real.exp ((D8.zGrade (atC γ) : ℝ) * D0.tube hd ε h) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hc := Copies.scalar_bound Q L₀ p x.P w hd θ (atC γ)
  have hr := rate_pos hd ε h
  unfold WC coeff Fibre.raw
  rw [term_grade, norm_mul, norm_mul, norm_mul, norm_pow]
  exact price_ineq hm hz' hc (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    (norm_nonneg _) (Real.exp_pos _).le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (pow_nonneg hr.le _) (Real.exp_pos _).le

/-- The nonzero sum sits entirely on the filtered, positively graded support. -/
theorem reduce_sum (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    unmarkedC hd Q ε h p x w η a u z v θ c₀ ≤
      ∑ γ ∈ liveSet hd Q ε h p x w η, r₀ ^ N₀ γ * A₀ γ := by
  rw [unmarkedC, liveSet, sum_filter]
  refine sum_le_sum fun γ _ => ?_
  by_cases hs : singlesC hd Q ε h p x w γ = ∅
  · rw [if_pos hs]
    by_cases hn : Fibre.raw hd Q ε h p x w η a u z v θ γ.1 = 0
    · rw [WC, hn, norm_zero, zero_mul, zero_mul, zero_mul]
      exact ite_nonneg (mul_nonneg (pow_nonneg (rate_pos hd ε h).le _)
        (coeff_nonneg hd Q ε h p x w η a v γ)) le_rfl
    · rw [if_pos (mem_filter.mp (mem_liveSet hd Q ε h p x w η a u z v θ hx hw γ hs hn)).2]
      exact paid hd Q ε h p x w η a u z v θ hx hw hu hz γ
  · rw [if_neg hs, if_neg (fun h' => hs h'.1)]

/-- A degree estimate for coefficients of intrinsic order `n`. The scale pays for
the replay stage and the reserved per-degree word count. -/
def SliceBound (s : Finset Γ₀) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∑ γ ∈ s.filter (fun γ => N₀ γ = n), A₀ γ ≤
      ((D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 + Real.log (D0.base0 hd ε h) / 2) *
        (2 * scale hd ε h) ^ n

def localSet : Finset Γ₀ :=
  (liveSet hd Q ε h p x w η).filter fun γ => z4Free (atC γ) ∧ W2.SitesConnected L₀ (atC γ)

def readerSet : Finset Γ₀ :=
  (liveSet hd Q ε h p x w η).filter fun γ => ¬ z4Free (atC γ)

theorem supported_partition :
    (∑ γ ∈ liveSet hd Q ε h p x w η, r₀ ^ N₀ γ * A₀ γ) =
      (∑ γ ∈ localSet hd Q ε h p x w η, r₀ ^ N₀ γ * A₀ γ) +
      (∑ γ ∈ readerSet hd Q ε h p x w η, r₀ ^ N₀ γ * A₀ γ) := by
  rw [localSet, readerSet, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun γ hγ => ?_
  by_cases hf : z4Free (atC γ)
  · have hn := (mem_filter.mp hγ).2.2.1
    rw [if_pos ⟨hf, sites_connected hd Q ε h p x w γ hf hn⟩, if_neg (not_not.mpr hf), add_zero]
  · rw [if_neg (fun h' => hf h'.1), if_pos hf, zero_add]

end Support

/-- Sum the bounds for positive degrees without assuming a uniform cutoff. -/
lemma sum_scaled {ι : Type} (s : Finset ι) (k : ι → ℕ) (a : ι → ℝ)
    {C r b : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : r * b ≤ 1 / 2)
    (hk : ∀ i ∈ s, 0 < k i)
    (ha : ∀ n : ℕ, 0 < n → ∑ i ∈ s.filter (fun i => k i = n), a i ≤ C * b ^ n) :
    ∑ i ∈ s, r ^ k i * a i ≤ C := by
  let N := s.sup k
  have hm : ∀ i ∈ s, k i - 1 ∈ range N := by
    intro i hi
    have hle : k i ≤ N := le_sup (f := k) hi
    have := hk i hi
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun i => k i - 1) hm]
  calc
    _ ≤ ∑ n ∈ range N, C * ((1/2 : ℝ) ^ n * (1 - 1/2)) := by
      refine sum_le_sum fun n _ => ?_
      have he : s.filter (fun i => k i - 1 = n) = s.filter (fun i => k i = n + 1) := by
        ext i
        simp only [mem_filter]
        exact and_congr_right fun hi => by have := hk i hi; omega
      rw [he, show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_succ]
      calc
        _ = r ^ (n+1) * ∑ i ∈ s.filter (fun i => k i = n+1), a i := by
          rw [mul_sum]
          exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ ≤ r ^ (n+1) * (C * b ^ (n+1)) :=
          mul_le_mul_of_nonneg_left (ha _ (Nat.succ_pos n)) (by positivity)
        _ = C * (r*b)^(n+1) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) hC
    _ ≤ C := by
      rw [← mul_sum, ← sum_mul, geom_sum_mul_neg]
      exact mul_le_of_le_one_right hC (sub_le_self _ (by positivity))


/-- Word-by-word estimates for the two kinds of support. Neither estimate has
a quadrature selector, a fugacity or a permanent-site multiplier. -/
def Slices (readers : Bool) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    SliceBound hd Q ε h p x w η a v (if readers then readerSet hd Q ε h p x w η
      else localSet hd Q ε h p x w η)

def TimeSlices : Prop := Slices false
def ReaderSlices : Prop := Slices true

end P3bcx

namespace P3bcx

/-! ## A necessary test for links at saturated roots -/

section Mass
variable {d : ℕ} (L : Plan d) (x : Instc d)

/-- Only roots below saturation can change their factors in the mask law. -/
def Stable (r : D8.Request x) (D E : D8.Labels x) : Prop :=
  ∀ q ∈ D8.roots L x r, ∀ j ∈ E, j ∉ D → D8.massAt L x r q j ≠ 0 →
    1 ≤ ∑ k ∈ D, D8.massAt L x r q k

theorem stoppedProb_stable (hρ : SCShort.ThDensOK L.block.thDens)
    (r : D8.Request x) (D E : D8.Labels x) (h : Stable L x r D E) (B : D8.Mask d) :
    D8.stoppedProb L x r (D ∪ E) B = D8.stoppedProb L x r D B := by
  unfold D8.stoppedProb
  refine prod_congr rfl fun q hq => ?_
  dsimp only
  by_cases hs : 1 ≤ ∑ k ∈ D, D8.massAt L x r q k
  · have hs' := hs.trans (sum_le_sum_of_subset_of_nonneg
        (show D ⊆ D ∪ E from subset_union_left) (fun k _ _ => P7.mass_nonneg L x r q k))
    have h₁ := thTail_eq_zero_of_one_le hρ hs
    have h₂ := thTail_eq_zero_of_one_le hρ hs'
    unfold SCShort.thTail at h₁ h₂ ⊢
    have he := (sub_eq_zero.mp h₂).symm.trans (sub_eq_zero.mp h₁)
    rw [he]
  · have he : ∑ k ∈ D ∪ E, D8.massAt L x r q k = ∑ k ∈ D, D8.massAt L x r q k := by
      refine (sum_subset subset_union_left fun j hj hj' => ?_).symm
      exact by_contra fun hn => hs (h q hq j ((mem_union.mp hj).resolve_left hj') hj' hn)
    rw [he]

end Mass

section Family
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "PL" => (List (Part d x.t))
local notation "R₀" => (altAgy.PartEquiv L₀ p x w)

/-- An emission list which does not change any stop used in the first list. -/
def StableOn (b c : PL) : Prop :=
  ∀ e ∈ P7.ordered x b, e.2.1.term = .z4 →
    Stable L₀ x (P7.ask x w hd e) (P7.deliveries x w b) (P7.deliveries x w c)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "W" => (rawExact hd Q ε h p x w η a u z v θ)
local notation "W₀" => (Fibre.raw hd Q ε h p x w η a u z v θ)

/-- Mean change of a single incidence at a fixed delivery set. -/
def meanChange (e : P7.Entry d) (D : D8.Labels x) : ℂ :=
  ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
    (D8.stoppedProb L₀ x (P7.ask x w hd e) D B : ℂ) *
      unitChange L₀ p x η (P7.ask x w hd e) B v

def rowsAt (c : PL) (D : D8.Labels x) : ℂ :=
  ((P7.ordered x c).map fun e =>
    unitFixedRow L₀ p x w hd η e *
      if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e then
        meanChange hd Q ε h p x w η v e D else 1).prod

local notation "Row₀" => (rowsAt hd Q ε h p x w η v)
local notation "Del₀" => (P7.deliveries x w)

theorem rowsAt_stable {b c : PL} (hs : StableOn hd Q ε h x w b c) :
    Row₀ b (Del₀ b ∪ Del₀ c) = unitStoppedRows L₀ p x w b hd η v := by
  rw [unitStoppedRows_eq_listProd, rowsAt]
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  by_cases ha : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e
  · rw [if_pos ha, if_pos ha]
    unfold meanChange
    refine congrArg (HMul.hMul (unitFixedRow L₀ p x w hd η e)) (Finset.sum_congr rfl fun B _ => ?_)
    rw [stoppedProb_stable L₀ x (th_ok hd Q ε h) _ _ _ (hs e he ha.2.1) B]
  · rw [if_neg ha, if_neg ha]

theorem stoppedRows_at {b c : PL} (hs' : StableOn hd Q ε h x w c b) :
    unitStoppedRows L₀ p x w (b ++ c) hd η v =
      Row₀ b (Del₀ b ∪ Del₀ c) * unitStoppedRows L₀ p x w c hd η v := by
  rw [← rowsAt_stable hd Q ε h p x w η v hs', unitStoppedRows_eq_listProd,
    P1.ordered_append, List.map_append, List.prod_append, P1.deliveries_append, union_comm (Del₀ c)]
  rfl

/-- External deliveries in the reader rows. All remaining factors are the D8 ones. -/
def rawAt (c : PL) (E : D8.Labels x) : ℂ :=
  mon (D8.uGrade c) u * z ^ D8.zGrade c *
    (Readers.outer L₀ p x w c η a *
      ((if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0) *
        Row₀ c (Del₀ c ∪ E))) * Copies.scalar Q L₀ p x.P w θ c

local notation "At₀" => (rawAt hd Q ε h p x w η a u z v θ)

theorem raw_at_append {b c : PL} (hdj : Disjoint (matDarts x b) (matDarts x c))
    (hs' : StableOn hd Q ε h x w c b) :
    W (b ++ c) = At₀ b (Del₀ c) * W c := by
  have hnd : (P7.Matrix.darts x (P7.matrixRows x (b ++ c))).Nodup ↔
      (P7.Matrix.darts x (P7.matrixRows x b)).Nodup ∧
      (P7.Matrix.darts x (P7.matrixRows x c)).Nodup := by
    rw [darts_matrixRows_append, List.nodup_append]
    constructor
    · rintro ⟨h₁, h₂, _⟩
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, h₂, fun a ha a' ha' he => ?_⟩
      subst a'
      exact disjoint_left.mp hdj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr ha')
  have hu : D8.uGrade (b ++ c) = D8.uGrade b + D8.uGrade c := by
    simp only [D8.uGrade, List.map_append, List.sum_append]
  have hmon : mon (D8.uGrade (b ++ c)) u = mon (D8.uGrade b) u * mon (D8.uGrade c) u := by
    rw [hu]
    simp [mon, pow_add]
    ring
  have hz : D8.zGrade (b ++ c) = D8.zGrade b + D8.zGrade c := by
    simp only [D8.zGrade, List.map_append, List.sum_append]
  have ho : Readers.outer L₀ p x w (b ++ c) η a =
      Readers.outer L₀ p x w b η a * Readers.outer L₀ p x w c η a := by
    simp only [Readers.outer, List.map_append, List.prod_append]
  unfold rawExact rawAt
  rw [hmon, hz, pow_add, ho, scalar_append Q L₀ p x w θ b c,
    stoppedRows_at hd Q ε h p x w η v hs']
  simp only [hnd]
  by_cases hb : (P7.Matrix.darts x (P7.matrixRows x b)).Nodup <;>
    by_cases hc : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup
  · simp [hb, hc]; ring
  all_goals simp [hb, hc]

theorem raw_append {b c : PL} (hdj : Disjoint (matDarts x b) (matDarts x c))
    (hs : StableOn hd Q ε h x w b c) (hs' : StableOn hd Q ε h x w c b) :
    W (b ++ c) = W b * W c := by
  rw [raw_at_append hd Q ε h p x w η a u z v θ hdj hs', rawAt,
    rowsAt_stable hd Q ε h p x w η v hs]
  rfl

/-- A representative of a tagged placement, allowing permutation and tape transport. -/
def Realized (c : PL) : Prop :=
  ∃ (q : W2.Placed hd Q ε h p x w) (b : PL), q.1.2.Perm b ∧ List.Forall₂ R₀ b c

theorem realized_get (hx : OK (L₀).K ε p x) (i : Fin (C₀).length) :
    Realized hd Q ε h p x w ((C₀).get i) := by
  refine ⟨P1.ePl hd Q ε h p x w hx i, _, List.Perm.refl _, ?_⟩
  rw [P1.ePl_spec]
  exact List.forall₂_same.mpr fun I _ => PartEquiv.refl L₀ p x w I

private theorem rel_append {α : Type} {R : α → α → Prop} {a b c d : List α}
    (hab : List.Forall₂ R a b) (hcd : List.Forall₂ R c d) :
    List.Forall₂ R (a ++ c) (b ++ d) := by
  induction hab with
  | nil => exact hcd
  | cons h _ ih => exact .cons h ih

theorem realized_append (hx : OK (L₀).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
    {b c : PL} (hb : Realized hd Q ε h p x w b) (hc : Realized hd Q ε h p x w c)
    (hsep : Disjoint (Fibre.footprint L₀ b) (Fibre.footprint L₀ c))
    (hwall : ∀ I ∈ c, I.recd.base.tkind ≠ .wall) :
    Realized hd Q ε h p x w (b ++ c) := by
  obtain ⟨q, b', hpb, hfb⟩ := hb
  obtain ⟨r, c', hpc, hfc⟩ := hc
  let T := Fibre.footprint L₀ b
  let sel := P1.selT hd Q ε h x T
  have hq : Fibre.footprint L₀ q.1.2 = T :=
    (W2.footprint_perm L₀ hpb).trans (W2.footprint_of_forall2_sites hfb)
  have hr : Fibre.footprint L₀ r.1.2 = Fibre.footprint L₀ c :=
    (W2.footprint_perm L₀ hpc).trans (W2.footprint_of_forall2_sites hfc)
  have hm : W2.Mergeable hd Q ε h p x w sel q r := by
    refine ⟨by rw [hq, hr]; exact hsep, fun I hI => ?_, fun I hI => ⟨?_, ?_⟩⟩
    · refine decide_eq_true (show Fibre.sites L₀ I ⊆ T from ?_)
      rw [← hq]
      exact fun s hs => (W2.mem_footprint_iff ..).mpr ⟨I, hI, hs⟩
    · refine decide_eq_false (show ¬ Fibre.sites L₀ I ⊆ T from ?_)
      obtain ⟨s, hs⟩ := W2.sites_nonempty L₀ I
      have hm : s ∈ Fibre.footprint L₀ r.1.2 := (W2.mem_footprint_iff ..).mpr ⟨I, hI, hs⟩
      rw [hr] at hm
      exact fun hsub => disjoint_left.mp hsep (hsub hs) hm
    · obtain ⟨J, hJ, hIJ⟩ := P1.forall₂_mem_left' hfc (hpc.mem_iff.mp hI)
      rw [hIJ.recd]
      exact hwall _ hJ
  obtain ⟨e, he⟩ := W2.placed_split_equiv hd Q ε h p x w hx hw θ sel
    (fun _ _ hIJ => P1.selT_congr' p T hIJ)
  let pair := (⟨(q, r), hm⟩ : {pr : W2.Placed hd Q ε h p x w × W2.Placed hd Q ε h p x w //
    W2.Mergeable hd Q ε h p x w sel pr.1 pr.2})
  have hp := he (e.symm pair)
  rw [Equiv.apply_symm_apply] at hp
  obtain ⟨hp', hf₁, hf₂, _, _⟩ := hp
  obtain ⟨b₁, hb₁, hf₁'⟩ := P1.forall₂_perm hf₁ hpb
  obtain ⟨c₁, hc₁, hf₂'⟩ := P1.forall₂_perm hf₂ hpc
  refine ⟨(e.symm pair).1, b₁ ++ c₁, hp'.trans (hb₁.append hc₁), ?_⟩
  exact rel_append (P1.forall₂_trans (T := R₀) (fun _ _ _ h₁ h₂ => h₁.trans h₂) hf₁' hfb)
    (P1.forall₂_trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hf₂' hfc)

theorem unmarked_append {b c : PL}
    (hb : Fibre.unmarked L₀ p b) (hc : Fibre.unmarked L₀ p c) :
    Fibre.unmarked L₀ p (b ++ c) := by
  rw [unmarked_iff_forall] at *
  intro I hI
  exact (List.mem_append.mp hI).elim (hb I) (hc I)

theorem no_reader (c : PL) (hz : z4Free c) (b : PL) : StableOn hd Q ε h x w c b := by
  intro e he hez
  obtain ⟨I, hI, hq⟩ := List.mem_flatMap.mp he
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
  exact (hz I hI q hq' hez).elim

theorem stable_append {b c c' : PL} (h₁ : StableOn hd Q ε h x w b c)
    (h₂ : StableOn hd Q ε h x w b c') : StableOn hd Q ε h x w b (c ++ c') := by
  intro e he hz q hq j hj
  rw [P1.deliveries_append] at hj
  exact (mem_union.mp hj).elim (h₁ e he hz q hq j) (h₂ e he hz q hq j)

/-- An unmarked component together with its actual footprint, weight and empty
permanent signature. Tape transport is accounted for before passing to indices. -/
theorem realized_comp (hx : OK (L₀).K ε p x) (hw : x.P.live w) {c : PL}
    (hr : Realized hd Q ε h p x w c) (hc : IsComp hd Q ε h p x w c)
    (hu : Fibre.unmarked L₀ p c) :
    ∃ γ : Comp hd Q ε h p x w, fp hd Q ε h p x w γ.1 = Fibre.footprint L₀ c ∧
      dts hd Q ε h p x w γ.1 = matDarts x c ∧ W₀ γ.1 = W c ∧
      singlesC hd Q ε h p x w γ = ∅ ∧ sigC hd Q ε h p x w γ = ∅ := by
  obtain ⟨q, b, hp, hf⟩ := hr
  let i := (P1.ePl hd Q ε h p x w hx).symm q
  have hi : (C₀).get i = q.1.2 := P1.get_ePl_symm hd Q ε h p x w hx q
  have hb := P1.isComp_of_forall₂ hd Q ε h x w p
    (P1.forall₂_symm' (fun _ _ hIJ => hIJ.symm) hf) hc
  have hci : IsComp hd Q ε h p x w ((C₀).get i) := by
    rw [hi]
    refine ⟨fun he => hb.1 ?_, fun ho => hb.2.1 (fun I hI => ho I (hp.symm.subset hI)),
      fun l r hlr => hb.2.2 l r (hp.symm.trans hlr)⟩
    exact List.eq_nil_of_length_eq_zero (by rw [← hp.length_eq, he]; rfl)
  have hui : Fibre.unmarked L₀ p ((C₀).get i) := by
    rw [hi, unmarked_iff_forall]
    intro I hI k
    obtain ⟨J, hJ, hIJ⟩ := P1.forall₂_mem_left' hf (hp.subset hI)
    rw [hIJ.src, hIJ.spans]
    exact (unmarked_iff_forall L₀ p c).mp hu J hJ k
  obtain ⟨hkey, hsig⟩ := (Fibre.unmarked_iff hd Q ε h p x w i).mp hui
  refine ⟨⟨i, hci⟩, ?_, ?_, ?_, ?_, congrArg Subtype.val hsig⟩
  · change Fibre.footprint L₀ ((C₀).get i) = _
    rw [hi, W2.footprint_perm L₀ hp, W2.footprint_of_forall2_sites hf]
  · change matDarts x ((C₀).get i) = _
    rw [hi, W2.matDarts_perm x hp, W2.matDarts_of_forall2_sites hf]
  · change W₀ i = _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw, hi,
      rawExact_perm hd Q ε h p x w η a u z v θ hp,
      listForall2_rawExact hd Q ε h p x w η a u z v θ hf]
  · simp [singlesC, hkey, Fibre.blank]

theorem hub_comp {b : PL} {H : Part d x.t}
    (hh : H ∈ b) (hreq : ¬ isOptPart L₀ p x H)
    (hl : ∀ I ∈ b, P1.LinkP hd Q ε h x w H I) :
    IsComp hd Q ε h p x w b := by
  refine ⟨fun he => by simp [he] at hh, fun ho => hreq (ho H hh), ?_⟩
  intro l r hp h₁ h₂
  rw [P1.linked_iff]
  rcases List.mem_append.mp (hp.subset hh) with hH | hH
  · obtain ⟨J, hJ⟩ := List.exists_mem_of_ne_nil _ h₂
    exact ⟨H, hH, J, hJ, hl J (hp.symm.subset (List.mem_append_right _ hJ))⟩
  · obtain ⟨I, hI⟩ := List.exists_mem_of_ne_nil _ h₁
    exact ⟨I, hI, H, hH, P1.linkP_symm hd Q ε h x w (hl I (hp.symm.subset (List.mem_append_left _ hI)))⟩

/-- Data are checked on the individual placements and pairs of placements only.
No existence of placements for subsets is required. -/
structure FamilyData {ι : Type} (b : PL) (H : Part d x.t) (f : ι → PL) : Prop where
  base : Realized hd Q ε h p x w b
  hub : H ∈ b
  required : ¬ isOptPart L₀ p x H
  linked : ∀ I ∈ b, P1.LinkP hd Q ε h x w H I
  unmarked : Fibre.unmarked L₀ p b
  leaf : ∀ i, Realized hd Q ε h p x w (f i)
  occupied : ∀ i, (Fibre.footprint L₀ (f i)).Nonempty
  clear : ∀ i, ∀ I ∈ f i, I.recd.base.tkind ≠ .wall
  free : ∀ i, Fibre.unmarked L₀ p (f i)
  reads : ∀ i, ∀ I ∈ f i, Reads hd Q ε h x w [H] [I]
  readerFree : ∀ i, z4Free (f i)
  sep : ∀ i, Disjoint (Fibre.footprint L₀ b) (Fibre.footprint L₀ (f i))
  darts : ∀ i, Disjoint (matDarts x b) (matDarts x (f i))
  pairs : ∀ i j, i ≠ j → Disjoint (Fibre.footprint L₀ (f i)) (Fibre.footprint L₀ (f j))
  dpairs : ∀ i j, i ≠ j → Disjoint (matDarts x (f i)) (matDarts x (f j))

structure Star {ι : Type} (b : PL) (H : Part d x.t) (f : ι → PL) : Prop extends
    FamilyData hd Q ε h p x w b H f where
  stable : ∀ i, StableOn hd Q ε h x w b (f i)

local notation "F₀" => (Fibre.footprint L₀)
local notation "T₀" => (matDarts x)

/-- The same envelope as `WC`, on representatives before tape transport. -/
def price (c : PL) : ℝ :=
  ‖W c‖ * Real.exp (δK hd ε h * ((F₀ c).card : ℝ)) * 2 ^ (T₀ c).card

local notation "P₀" => (price hd Q ε h p x w η a u z v θ)

theorem price_append {b c : PL} (hfp : Disjoint (F₀ b) (F₀ c))
    (hdt : Disjoint (T₀ b) (T₀ c)) (hs : StableOn hd Q ε h x w b c)
    (hs' : StableOn hd Q ε h x w c b) :
    P₀ (b ++ c) = P₀ b * P₀ c := by
  unfold price
  rw [raw_append hd Q ε h p x w η a u z v θ hdt hs hs', W2.footprint_append,
    matDarts_append, card_union_of_disjoint hfp, card_union_of_disjoint hdt,
    norm_mul, Nat.cast_add, mul_add, Real.exp_add, pow_add]
  ring

variable {ι : Type} {b : List (Part d x.t)} {H : Part d x.t} {f : ι → List (Part d x.t)}

def priceAt (b : PL) (E : D8.Labels x) : ℝ :=
  ‖At₀ b E‖ * Real.exp (δK hd ε h * ((F₀ b).card : ℝ)) * 2 ^ (T₀ b).card

theorem assemble_leaves (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : FamilyData hd Q ε h p x w b H f) (s : Finset ι) :
    ∃ c : PL, Realized hd Q ε h p x w (b ++ c) ∧
      F₀ c = s.biUnion (fun i => F₀ (f i)) ∧ T₀ c = s.biUnion (fun i => T₀ (f i)) ∧
      Fibre.unmarked L₀ p c ∧ z4Free c ∧ Del₀ c = s.biUnion (fun i => Del₀ (f i)) ∧
      (∀ I ∈ c, Reads hd Q ε h x w [H] [I]) ∧
      P₀ c = ∏ i ∈ s, P₀ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], by simpa using hs.base, by simp [W2.footprint_nil], by simp [matDarts_nil],
      (unmarked_iff_forall ..).mpr (by simp), z4Free_nil, ?_, by simp, ?_⟩
    · have hem : Del₀ [] = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j => by rw [P1.mem_deliveries]; simp
      simp [hem]
    · simp [price, rawExact_nil, W2.footprint_nil, matDarts_nil]
  | @insert i s hi ih =>
    obtain ⟨c, hr, hf, hd', hu, hz, hst, hl, hp⟩ := ih
    have hF : Disjoint (F₀ c) (F₀ (f i)) := by
      rw [hf]
      exact disjoint_left.mpr fun q hq hq' => by
        obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hq
        exact disjoint_left.mp (hs.pairs j i (fun he => hi (he ▸ hj))) hj' hq'
    have hD : Disjoint (T₀ c) (T₀ (f i)) := by
      rw [hd']
      exact disjoint_left.mpr fun q hq hq' => by
        obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hq
        exact disjoint_left.mp (hs.dpairs j i (fun he => hi (he ▸ hj))) hj' hq'
    refine ⟨c ++ f i, ?_, ?_, ?_, unmarked_append hd Q ε h p x hu (hs.free i),
      z4Free_append.mpr ⟨hz, hs.readerFree i⟩, ?_,
      fun I hI => (List.mem_append.mp hI).elim (hl I) (hs.reads i I), ?_⟩
    · rw [← List.append_assoc]
      refine realized_append hd Q ε h p x w hx hw θ hr (hs.leaf i) ?_ (hs.clear i)
      rw [W2.footprint_append, disjoint_union_left]
      exact ⟨hs.sep i, hF⟩
    · rw [W2.footprint_append, hf, biUnion_insert, union_comm]
    · rw [matDarts_append, hd', biUnion_insert, union_comm]
    · rw [P1.deliveries_append, hst, biUnion_insert, union_comm]
    · rw [price_append hd Q ε h p x w η a u z v θ hF hD (no_reader hd Q ε h x w c hz _)
          (no_reader hd Q ε h x w _ (hs.readerFree i) _), hp, prod_insert hi, mul_comm]

theorem subset_comp (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : FamilyData hd Q ε h p x w b H f) (s : Finset ι) :
    ∃ γ : Comp hd Q ε h p x w,
      fp hd Q ε h p x w γ.1 = F₀ b ∪ s.biUnion (fun i => F₀ (f i)) ∧
      WC hd Q ε h p x w η a u z v θ γ = priceAt hd Q ε h p x w η a u z v θ b (s.biUnion (fun i => Del₀ (f i))) * ∏ i ∈ s, P₀ (f i) ∧
      singlesC hd Q ε h p x w γ = ∅ ∧ sigC hd Q ε h p x w γ = ∅ := by
  obtain ⟨c, hr, hf, hd', hu, hz, hst, hl, hp⟩ :=
    assemble_leaves hd Q ε h p x w η a u z v θ hx hw hs s
  have hc : IsComp hd Q ε h p x w (b ++ c) := by
    refine hub_comp hd Q ε h p x w (List.mem_append_left _ hs.hub) hs.required ?_
    intro I hi
    exact (List.mem_append.mp hi).elim (hs.linked I) fun hI => Or.inr (Or.inl (hl I hI))
  obtain ⟨γ, hF, hD, hW, hsing, hsig⟩ := realized_comp hd Q ε h p x w η a u z v θ hx hw
    hr hc (unmarked_append hd Q ε h p x hs.unmarked hu)
  refine ⟨γ, by rw [hF, W2.footprint_append, hf], ?_, hsing, hsig⟩
  have hsep : Disjoint (F₀ b) (F₀ c) := by
    rw [hf]
    refine disjoint_left.mpr fun q hq hq' => ?_
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hq'
    exact disjoint_left.mp (hs.sep j) hq hj
  have hdt : Disjoint (T₀ b) (T₀ c) := by
    rw [hd']
    refine disjoint_left.mpr fun q hq hq' => ?_
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hq'
    exact disjoint_left.mp (hs.darts j) hq hj
  unfold WC priceAt
  unfold price at hp ⊢
  rw [hW, hF, hD, raw_at_append hd Q ε h p x w η a u z v θ hdt
    (no_reader hd Q ε h x w c hz _), hst, W2.footprint_append, matDarts_append,
    card_union_of_disjoint hsep, card_union_of_disjoint hdt, norm_mul, Nat.cast_add, mul_add,
    Real.exp_add, pow_add]
  rw [← hp]
  ring

theorem footprint_reflects (hs : FamilyData hd Q ε h p x w b H f) {s t : Finset ι}
    (he : F₀ b ∪ s.biUnion (fun i => F₀ (f i)) = F₀ b ∪ t.biUnion (fun i => F₀ (f i))) :
    s ⊆ t := by
  intro i hi
  obtain ⟨q, hq⟩ := hs.occupied i
  have hq' : q ∈ F₀ b ∪ s.biUnion (fun i => F₀ (f i)) :=
    mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hq⟩)
  rw [he] at hq'
  rcases mem_union.mp hq' with hbase | hleaf
  · exact (disjoint_left.mp (hs.sep i) hbase hq).elim
  obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hleaf
  by_cases hij : i = j
  · exact hij.symm ▸ hj
  exact (disjoint_left.mp (hs.pairs i j hij) hq hj').elim

/-- Every subset of the leaves contributes a different term in the frozen linear
sum. Neither the support nor the dart prices are dropped. -/
theorem unmarkedC_ge_families [Fintype ι] (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : FamilyData hd Q ε h p x w b H f) {c : ℝ} (hc : 0 ≤ c) :
    (∑ s : Finset ι, priceAt hd Q ε h p x w η a u z v θ b (s.biUnion (fun i => Del₀ (f i))) *
      ∏ i ∈ s, P₀ (f i)) ≤ unmarkedC hd Q ε h p x w η a u z v θ c := by
  choose γ hγ using subset_comp hd Q ε h p x w η a u z v θ hx hw hs
  have hinj : Function.Injective γ := by
    intro s t he
    have he' := ((hγ s).1.symm.trans (congrArg (fun y : Comp hd Q ε h p x w =>
      fp hd Q ε h p x w y.1) he)).trans (hγ t).1
    exact Subset.antisymm (footprint_reflects hd Q ε h p x w hs he')
      (footprint_reflects hd Q ε h p x w hs he'.symm)
  unfold unmarkedC
  refine le_trans ?_ (sum_le_of_injOn (s := univ) hinj.injOn (fun _ _ => mem_univ _) ?_)
  · refine sum_le_sum fun s _ => ?_
    obtain ⟨_, hw', h₁, h₂⟩ := hγ s
    rw [if_pos h₁, h₂, card_empty, pow_zero, mul_one, hw']
  · intro y _
    split
    · exact mul_nonneg (WC_nonneg ..) (pow_nonneg hc _)
    · exact le_rfl

theorem unmarkedC_ge_star [Fintype ι] (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : Star hd Q ε h p x w b H f) {c : ℝ} (hc : 0 ≤ c) :
    P₀ b * ∏ i, (1 + P₀ (f i)) ≤ unmarkedC hd Q ε h p x w η a u z v θ c := by
  rw [prod_one_add, powerset_univ, Finset.mul_sum]
  refine le_trans (sum_le_sum fun s _ => ?_)
    (unmarkedC_ge_families hd Q ε h p x w η a u z v θ hx hw hs.toFamilyData hc)
  have he : Row₀ b (Del₀ b ∪ s.biUnion (fun i => Del₀ (f i))) = unitStoppedRows L₀ p x w b hd η v := by
    obtain ⟨c, _, _, _, _, _, he, _, _⟩ :=
      assemble_leaves hd Q ε h p x w η a u z v θ hx hw hs.toFamilyData s
    rw [← he]
    apply rowsAt_stable
    intro e h₁ h₂ q hq j hj
    rw [he] at hj
    obtain ⟨i, _, hj'⟩ := mem_biUnion.mp hj
    exact hs.stable i e h₁ h₂ q hq j hj'
  rw [priceAt, rawAt, he]
  exact le_rfl

/-- A necessary test involving only the weights of individual placements. -/
theorem price_test [Fintype ι] (h3 : P3b) (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hu : u ≠ 0) (hur : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (hz : z ≠ 0) (hzr : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hv : v ∈ InterpLog.tube (L₀).K.rv) (hw : x.P.live w)
    (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hs : Star hd Q ε h p x w b H f) :
    P₀ b * ∏ i, (1 + P₀ (f i)) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h) :=
  (unmarkedC_ge_star hd Q ε h p x w η a u z v θ hx hw hs (altCore.cperm_pos hd ε h).le).trans
    (h3 hd Q ε h p x hx ht hn u hu hur z hz hzr v hv w hw hm η hη a θ)

end Family

/-- A quantitative test for the frozen bound. This is a condition on individual
placements and pairs, with no sum over component configurations. Even the weight of
the central placement may decay as `r ^ n`. -/
def StarAt {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (α r ω A B : ℝ) (n : ℕ) : Prop :=
  ∃ (p : Par) (x : Instc d) (u : U3) (z v : ℂ) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (θ : Fin x.t → Fin m) (b : List (Part d x.t)) (H : Part d x.t)
    (f : Fin n → List (Part d x.t)),
    OK (plan hd Q ε h).K ε p x ∧ (plan hd Q ε h).block.g < x.t ∧ x.t < x.P.S.card ∧
    u ≠ 0 ∧ (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) ∧ z ≠ 0 ∧ ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν ∧
    v ∈ InterpLog.tube (plan hd Q ε h).K.rv ∧ x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧
    η.1 ∈ indepSets x.P.G x.P.S ∧ Star hd Q ε h p x w b H f ∧
    α * r ^ n ≤ price hd Q ε h p x w η a u z v θ b ∧
    (∀ i, ω ≤ price hd Q ε h p x w η a u z v θ (f i)) ∧
    scoreE hd Q ε h p x w η a ≤ A + B * n

theorem not_p3b_of_stars {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    {α r ω A B : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hω : 0 ≤ ω) (hg : 1 < r * (1 + ω))
    (hs : ∀ n, StarAt hd Q ε h α r ω A B n) : ¬ P3b := by
  intro h3
  let χ := (D0.tolerance hd ε h).χ
  let C := Real.log (D0.base0 hd ε h)
  have hχ : 0 < χ := (D0.tolerance_pos hd ε h).1
  obtain ⟨n, hn⟩ := altCore.exists_pow_gt ((χ * A / 4 + C) / α) (χ * B / 4 / α) _ hg
  obtain ⟨p, x, u, z, v, w, η, a, θ, b, H, f, hx, ht, hsize, hu, hur, hz, hzr,
    hv, hw, hm, hη, hf, hb, hleaf, hscore⟩ := hs n
  have hprice := price_test hd Q ε h p x w η a u z v θ h3 hx ht hsize hu hur hz hzr hv hw hm hη hf
  apply hn.not_ge
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hα, mul_comm _ α, mul_pow, ← mul_assoc]
  have hprod : (1 + ω) ^ n ≤ ∏ i, (1 + price hd Q ε h p x w η a u z v θ (f i)) := by
    calc
      _ = ∏ _ : Fin n, (1 + ω) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => add_le_add le_rfl (hleaf i))
  refine (mul_le_mul hb hprod (by positivity) ((show 0 ≤ α * r ^ n by positivity).trans hb)).trans
    (hprice.trans ?_)
  change χ * scoreE hd Q ε h p x w η a / 4 + C ≤ _
  linarith only [mul_le_mul_of_nonneg_left hscore hχ.le]

/-! ## A sufficient variant allowing a different allocation of unmarked weights

The class bound allows one required configuration to use several decompositions.
For example, if an additional link does not change the weight, the separate
components can be used in the class sum. Domination is still required for every
class. The optional and marked bounds retain their original statements. -/

def Repriced : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ W : Comp hd Q ε h p x w → ℝ,
    (∀ γ, 0 ≤ W γ) ∧ (∀ γ, W γ ≤ WC hd Q ε h p x w η a u z v θ γ) ∧
    (∀ D k, (∑ i ∈ reqIdx hd Q ε h p x w D k,
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w i).card : ℝ)) *
          2 ^ (dts hd Q ε h p x w i).card) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, W γ) ∧
    (∑ γ, if singlesC hd Q ε h p x w γ = ∅ then W γ *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card else 0) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h)

/-- The original two pieces imply the variant by taking all the original weights. -/
theorem repriced_of_pieces (h1b : P1b) (h3b : P3b) : Repriced := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine ⟨WC hd Q ε h p x w η a u z v θ, WC_nonneg hd Q ε h p x w η a u z v θ, fun _ => le_rfl,
    fun D k => ?_, h3b hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ⟩
  obtain ⟨dec, hinj, hdec⟩ := h1b hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  refine (sum_le_sum fun i hi => ?_).trans
    (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
      (fun ρ _ => prod_nonneg fun γ _ => WC_nonneg hd Q ε h p x w η a u z v θ γ))
  obtain ⟨-, hr, hf, hd'⟩ := hdec i hi
  exact term_le (dec i) (δK_pos hd ε h).le hr (fun _ => norm_nonneg _) hf hd'
    le_rfl (by positivity)

/-- Only the two hypotheses about configurations and the unmarked sum are
replaced. All other pieces have their frozen types. -/
theorem fineCoreInterior_of_repriced (h2 : P2) (h3a : P3a) (hrp : Repriced) (h4 : P4) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3a hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  obtain ⟨W, hw0, hw1, hcls, hload⟩ :=
    hrp hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, W γ := by
    intro D k
    have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
    have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fp hd Q ε h p x w)
        (Fibre.raw hd Q ε h p x w η a u z v θ)
        (fun i => optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) := fun S =>
      altAgy.p1a_proof hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
    refine (cost_le_condCost hZ hA (δK hd ε h)).trans (le_trans ?_ (hcls D k))
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ _) (by positivity)
  have hfull : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC hd Q ε h p x w η a u z v θ γ :=
    fun D k => (hdom D k).trans (sum_le_sum fun _ _ =>
      prod_le_prod₀ (fun γ _ => hw0 γ) (fun γ _ => hw1 γ))
  let S : altCore.Fine hd Q ε h p x w η a u z v θ (δK hd ε h) :=
    { sysOf hd Q ε h p x hfull with W := W, W_nonneg := hw0, dom := hdom }
  refine ⟨δK hd ε h, δK_pos hd ε h, S, ?_, ?_⟩
  · refine (add_le_add (hr w hw hm η hη a θ) hload).trans (le_of_eq ?_)
    ring
  · refine le_trans ?_ (h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ)
    have hc := altCore.cperm_pos hd ε h
    refine sum_le_sum fun j _ => pow_le_pow_left₀ ?_ ?_ _
    · exact sum_nonneg fun γ _ => sum_nonneg fun A _ =>
        ite_nonneg (mul_nonneg (hw0 γ) (pow_nonneg hc.le _)) le_rfl
    · unfold altCore.FineSys.markedAt markedAtC
      refine sum_le_sum fun γ _ => sum_le_sum fun A _ => ?_
      change (if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
        W γ * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card else 0) ≤ _
      split
      · exact mul_le_mul_of_nonneg_right (hw1 γ) (pow_nonneg hc.le _)
      · exact le_rfl

end P3bcx

end CritFPTAS.CA1V2J.P16.P16K
end
