import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Caps
import CritFPTAS.CA1V2_P16K_v2_cx_Loads
import CritFPTAS.CA1V2_P16K2_Skeptic

/-!
# Endpoint costs at two radii

After discounting at the actual sites, peel any exceptional family at
first power from BOTH logarithms. This is useful for the initial walls.
The remaining marked family can be estimated at the activity radius
using one retained power per copy. For unmarked components the second
power comes from the degree. In the gas, only the predictable square
and the short, link and multipart errors need the radius comparison.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Budget
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 4096

lemma log_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ x := by
  simpa using Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hx)

lemma log_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1+(x+y)) ≤ Real.log (1+x) + y := by
  refine (Real.log_le_log (by positivity) (show 1 + (x+y) ≤ (1+x)*(1+y) by
    nlinarith only [mul_nonneg hx hy])).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  exact add_le_add le_rfl (log_le hy)

/-- Preserve the logarithm of the regular marked load, even for a
large exceptional load at the same time. -/
lemma log_sq_add {x y : ℝ} (hy : 0 ≤ y) :
    Real.log (1+(x+y)^2) ≤ Real.log (1+x^2) + 2*y := by
  have h : 1+(x+y)^2 ≤ (1+x^2)*(1+y)^2 := by
    nlinarith only [mul_nonneg hy (sq_nonneg (x-1)), sq_nonneg (x*y), hy,
      mul_nonneg hy (sq_nonneg x)]
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num
  linarith only [log_le hy]

section Abstract
variable {Γ J T : Type} [Fintype Γ] [DecidableEq Γ] [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T]
  (marks : Γ → Finset J) (free : Γ → Prop) (b : Γ → T) (M : Γ → ℝ)
  (S : Finset Γ)

def marked (j : J) : ℝ :=
  ∑ γ ∈ S, if j ∈ marks γ then 2 ^ ((marks γ).card - 1) * M γ else 0

def emptyAt (i : T) : ℝ :=
  ∑ γ ∈ S, if free γ ∧ b γ = i then M γ else 0

def joint : ℝ :=
  4 * (∑ i, Real.log (1 + emptyAt free b M S i)) +
    ∑ j, Real.log (1 + marked marks M S j ^ 2)

omit [Fintype Γ] [DecidableEq Γ] [Fintype J] in
lemma marked_nn (hM : ∀ c, 0 ≤ M c) (j : J) : 0 ≤ marked marks M S j :=
  sum_nonneg fun c _ => ite_nonneg (mul_nonneg (by positivity) (hM c)) le_rfl

omit [Fintype Γ] [DecidableEq Γ] [Fintype T] in
lemma emptyAt_nn (hM : ∀ c, 0 ≤ M c) (i : T) : 0 ≤ emptyAt free b M S i :=
  sum_nonneg fun c _ => ite_nonneg (hM c) le_rfl

omit [Fintype Γ] [DecidableEq Γ] in
lemma emptyAt_sum :
    ∑ i, emptyAt free b M S i = ∑ c ∈ S.filter free, M c := by
  unfold emptyAt
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : free c <;> simp [hc]

omit [Fintype Γ] [DecidableEq Γ] in
lemma marked_sum (n : Γ → ℕ) (hn : ∀ c, (marks c).card ≤ n c) (hM : ∀ c, 0 ≤ M c) :
    ∑ j, marked marks M S j ≤ ∑ c ∈ S, 4 ^ n c * M c := by
  unfold marked
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hM c)
  have hcard : ((marks c).card : ℝ) ≤ 2 ^ n c := by
    exact_mod_cast ((hn c).trans Nat.lt_two_pow_self.le)
  refine (mul_le_mul hcard (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((Nat.sub_le _ 1).trans (hn c))) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

/-- The exceptional mass is summed only once per component, even if
several of its marks occur at times charged by the regular family. -/
theorem remove (n : Γ → ℕ) (hn : ∀ c, (marks c).card ≤ n c) (hM : ∀ c, 0 ≤ M c) :
    joint marks free b M univ ≤ joint marks free b M (univ \ S) +
      6 * ∑ c ∈ S, 4 ^ n c * M c := by
  let D := univ \ S
  have h₁ : (∑ i, Real.log (1 + emptyAt free b M univ i)) ≤
      (∑ i, Real.log (1 + emptyAt free b M D i)) + ∑ i, emptyAt free b M S i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have he : emptyAt free b M univ i = emptyAt free b M D i + emptyAt free b M S i :=
      (sum_sdiff (subset_univ S)).symm
    rw [he]
    exact log_add (emptyAt_nn free b M D hM i) (emptyAt_nn free b M S hM i)
  have h₂ : (∑ j, Real.log (1 + marked marks M univ j ^ 2)) ≤
      (∑ j, Real.log (1 + marked marks M D j ^ 2)) + 2 * ∑ j, marked marks M S j := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have he : marked marks M univ j = marked marks M D j + marked marks M S j :=
      (sum_sdiff (subset_univ S)).symm
    rw [he]
    exact log_sq_add (marked_nn marks M S hM j)
  have h₃ : ∑ i, emptyAt free b M S i ≤ ∑ c ∈ S, 4 ^ n c * M c := by
    rw [emptyAt_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset free S) (fun i _ _ => hM i)).trans ?_
    exact sum_le_sum fun i _ => le_mul_of_one_le_left (hM i) (one_le_pow₀ (by norm_num))
  have h₄ := marked_sum marks M S n hn hM
  unfold joint
  unfold D at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

omit [Fintype Γ] [DecidableEq Γ] in
/-- The selected majorant can be different for empty and marked loads.
Hence no estimate of an unmarked first moment follows by multiplying a
square estimate by the horizon. -/
theorem by_loads (P R : Γ → ℝ) {q : ℝ} (hM : ∀ c, 0 ≤ M c)
    (hP : ∀ c ∈ S, free c → M c ≤ q ^ 2 * P c)
    (hR : ∀ c ∈ S, M c ≤ q * R c) :
    joint marks free b M S ≤ q ^ 2 *
      (4 * (∑ c ∈ S.filter free, P c) + ∑ j, marked marks R S j ^ 2) := by
  have he : (∑ i, Real.log (1 + emptyAt free b M S i)) ≤
      q ^ 2 * (∑ c ∈ S.filter free, P c) := by
    refine (sum_le_sum fun i _ => log_le (emptyAt_nn free b M S hM i)).trans ?_
    rw [emptyAt_sum, Finset.mul_sum]
    exact sum_le_sum fun c hc => hP c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  have hm : (∑ j, Real.log (1 + marked marks M S j ^ 2)) ≤
      q ^ 2 * (∑ j, marked marks R S j ^ 2) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => (log_le (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (marked_nn marks M S hM j) ?_ _
    unfold marked
    rw [Finset.mul_sum]
    refine sum_le_sum fun c hc => ?_
    split
    · rw [mul_left_comm q]
      exact mul_le_mul_of_nonneg_left (hR c hc) (by positivity)
    · rw [mul_zero]
  unfold joint
  linarith only [he,hm]

end Abstract

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)
local notation "q₀" => (r₀ / a₀)
local notation "b₀" => (SCCube.b20C δ₀)
local notation "χ₀" => (KBDTol.χ τ₀)
local notation "t₀" => (1 + KBDTol.ξ30 τ₀)

lemma twenty : 20 ≤ b₀ := by
  have hd' : 0 < min (1 / 8) (δ₀ / 4) := lt_min (by norm_num) (by
    exact div_pos (δK_pos hd ε h) (by norm_num))
  have hr : 16 ≤ 2 / min (1 / 8) (δ₀ / 4) :=
    (le_div_iff₀ hd').mpr (by linarith only [min_le_left (1/8 : ℝ) (δ₀ / 4)])
  unfold SCCube.b20C
  linarith only [hr]

lemma rate (h3 : P16K2.T3 hd ε h) : q₀ ^ 2 * t₀ ≤ χ₀ / 160 := by
  have ht := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (twenty hd ε h) (sq_nonneg q₀))
    (show 0 ≤ t₀ by positivity)
  linarith only [hm, P16K2Skeptic.load_le hd ε h h3]

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (f : Predict.Units hd Q ε h p x)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "B₀" => (D0.base0 hd ε h)

section Joint

variable (v : ℂ)
local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "F₀" => (fp hd Q ε h p x w)
local notation "σ₀" => (sigC hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "m₀" => (marksC hd Q ε h p x w)
local notation "s₀" => (singlesC hd Q ε h p x w)
local notation "T₀" => (Fin (x.t + 1))

def unpaid (γ : Γ₀) : Prop := γ ∈ restSet hd Q ε h p x w ∧ s₀ γ = ∅

variable (H : Fin (x.t + 1) → ℝ)
local notation "M₀" => (mass hd Q ε h p x v w η a H)
local notation "U₀" => (unpaid hd Q ε h p x w)

/-- The term at the larger radius has the same site discount,
z-grade, reader factors and permanent signature. -/
def componentRef (γ : Γ₀) : ℝ :=
  Real.exp (-(∑ i ∈ F₀ γ.1, H i)) *
    (a₀ ^ n₀ γ * P4cx.cost hd Q ε h p x w η a v γ * altCore.cperm hd ε h ^ (σ₀ γ).card)

local notation "R₀" => (componentRef hd Q ε h p x w η a v H)

theorem retain (γ : Γ₀) {k : ℕ} (hk : k ≤ n₀ γ) : M₀ γ ≤ q₀ ^ k * R₀ γ := by
  obtain ⟨hq,hq'⟩ := tube_div_act_range hd ε h
  have ha := (D0.activity hd ε h).choose_spec.1
  have hR : 0 ≤ R₀ γ :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (mul_nonneg (pow_nonneg ha.le _) (P4cx.cost_nonneg ..))
      (pow_nonneg (altCore.cperm_pos hd ε h).le _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' hk) hR)
  rw [componentRef, mul_left_comm, ← mul_assoc (q₀ ^ _), ← mul_assoc (q₀ ^ _),
    ← mul_pow, div_mul_cancel₀ _ ha.ne']
  exact le_rfl

lemma unmarked_eq (b : Γ₀ → T₀) (i : T₀) :
    unmarkedAt hd Q ε h p x v w η a H b i = emptyAt U₀ b M₀ univ i := by
  unfold unmarkedAt emptyAt
  simp only [unpaid, restSet, mem_filter, mem_univ, true_and, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h₁ : n₀ c = 1 ∧ (σ₀ c).Nonempty
  · simp only [h₁,true_and,not_true_eq_false,ite_false,false_and]
  by_cases h₂ : b c = i <;> simp only [h₁,not_false_eq_true,ite_true,true_and,h₂,
    ite_false,and_true,and_false]

variable (S : Finset (Comp hd Q ε h p x w))
local notation "D₀" => ((univ : Finset Γ₀) \ S)
local notation "X₀" => (∑ γ ∈ S, (4:ℝ) ^ n₀ γ * M₀ γ)

theorem joint_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (b : Γ₀ → T₀) :
    4 * (∑ i, extra hd Q ε h p x v w η a H b i) +
      (∑ j, Real.log (1 + markedAt hd Q ε h p x v w η a H j ^ 2)) ≤
    joint m₀ U₀ b M₀ D₀ + 6 * X₀ := by
  have hdeg (c : Γ₀) : (m₀ c).card ≤ n₀ c :=
    (Nat.le_add_left _ _).trans (P4cx.degree_le hd Q ε h p x w hx hw c)
  simp_rw [extra,unmarked_eq]
  exact remove m₀ U₀ b M₀ S n₀ hdeg (mass_nn hd Q ε h p x v w η a H)

/-- This inequality keeps the exact logarithms outside S. Its input
for S has the form used by InitialWall.initial_paid. -/
theorem joint_of_exception (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hH : ∀ i, 0 ≤ H i) (b : Γ₀ → T₀) (hb : ∀ γ, b γ ∈ F₀ γ.1)
    (hcost : 2 * (∑ i, H i) + joint m₀ U₀ b M₀ D₀ + 6 * X₀ ≤
      χ₀ * E₀ + 2 * Real.log B₀) :
    JointPrices hd Q ε h p x f v w η a := by
  refine ⟨H,hH,b,hb,?_⟩
  linarith only [joint_bound hd Q ε h p x w η a v H S hx hw b,hcost]

def regular : ℝ :=
  4 * (∑ c ∈ (D₀).filter U₀, R₀ c) + ∑ j, marked m₀ R₀ D₀ j ^ 2

/-- A first-degree component with empty signature and no singles must
be charged to S if present. First-degree nonempty signatures have
already been paid in the underlying packing estimate. -/
def FirstCovered : Prop :=
  ∀ γ : Γ₀, n₀ γ = 1 → σ₀ γ = ∅ → s₀ γ = ∅ → γ ∈ S

theorem joint_at_activity (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hfirst : FirstCovered hd Q ε h p x w S) (b : Γ₀ → T₀) :
    joint m₀ U₀ b M₀ D₀ ≤ q₀ ^ 2 * regular hd Q ε h p x w η a v H S := by
  refine by_loads m₀ U₀ b M₀ D₀ R₀ R₀ (mass_nn hd Q ε h p x v w η a H) ?_ ?_
  · intro c hc hfree
    have hpos : 0 < n₀ c := comp_degree_pos' hd Q ε h p x w hx hw c
    refine retain hd Q ε h p x w η a v H c ?_
    by_contra! hle
    have he : n₀ c = 1 := by omega
    have hn : σ₀ c = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hσ => (mem_filter.mp hfree.1).2 ⟨he,hσ⟩)
    exact (mem_sdiff.mp hc).2 (hfirst c he hn hfree.2)
  · intro c _
    simpa only [pow_one] using retain hd Q ε h p x w η a v H c
      (k := 1) (comp_degree_pos' hd Q ε h p x w hx hw c)

theorem joint_prices (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : P16K2.T3 hd ε h)
    (hE : 0 ≤ E₀) (hH : ∀ i, 0 ≤ H i)
    (hfirst : FirstCovered hd Q ε h p x w S)
    (hsite : (∑ i, H i) ≤ χ₀ * E₀ / 4 + Real.log B₀)
    (hcharge : X₀ ≤ χ₀ * E₀ / 16)
    (hreg : regular hd Q ε h p x w η a v H S ≤ 20 * t₀ * E₀) :
    JointPrices hd Q ε h p x f v w η a := by
  let b := Packing.lastSite hd Q ε h p x w
  refine joint_of_exception hd Q ε h p x w η a f v H S hx hw hH b
    (Packing.lastSite_mem hd Q ε h p x w) ?_
  have h₁ := (joint_at_activity hd Q ε h p x w η a v H S hx hw hfirst b).trans
    (mul_le_mul_of_nonneg_left hreg (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right (rate hd ε h h3) hE
  linarith only [h₁,h₂,hsite,hcharge]

end Joint

section Optional

/-- The assignment of gas errors to their sites can be chosen after
the component estimate. This only uses nonnegativity. -/
lemma log_sum {Γ : Type} (r : Γ → ℝ) (hr : ∀ c, 0 ≤ r c) (S : Finset Γ) :
    Real.log (1 + ∑ c ∈ S, r c) ≤ ∑ c ∈ S, Real.log (1 + r c) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    rw [sum_insert hc,sum_insert hc]
    have hS := sum_nonneg (s := S) fun i _ => hr i
    have hc' := hr c
    have hprod : 1 + (r c + ∑ i ∈ S, r i) ≤ (1+r c)*(1+∑ i ∈ S, r i) := by
      linarith only [mul_nonneg hc' hS]
    refine (Real.log_le_log (by positivity) hprod).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    exact add_le_add le_rfl ih

local notation "Γ₁" => (CutOptComp hd Q ε h p x w)
local notation "F₁" => (V2CX.sites hd Q ε h p x w)
local notation "R₁" => (atRadius hd Q ε h p x w η a)
local notation "A₁" => (V2CX.beforeShrink hd Q ε h p x w η a)
local notation "P₁" => (predOptComps hd Q ε h p x w)
local notation "N₁" => (n16EOptComps hd Q ε h p x w)
local notation "U₁" => (u4EOptComps hd Q ε h p x w)
local notation "C₁" => (shortOrMultiOptComps hd Q ε h p x w)
local notation "Z₁" => (V2CX.Markers.sys F₁ (V2CX.occupied hd Q ε h p x w))
local notation "Q₁" => (predictableSq hd Q ε h p x w η a)

def predictRef : ℝ := (Z₁).Qsum δ₀ A₁ P₁

theorem predict_shrink (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    Q₁ ≤ q₀ ^ 2 * predictRef hd Q ε h p x w η a := by
  obtain ⟨hq,hq'⟩ := tube_div_act_range hd ε h
  have hA := (D0.activity hd ε h).choose_spec.1
  have hprice (c : Γ₁) : R₁ c ≤ q₀ * A₁ c := by
    have hret : 1 ≤ V2CX.retained hd Q ε h p x w c := by
      unfold V2CX.retained
      split <;> decide
    have hR : 0 ≤ A₁ c := by unfold V2CX.beforeShrink; positivity
    refine (V2CX.shrink_price hd Q ε h p x w η a hx hw c).trans ?_
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hq.le hq' hret).trans_eq
      (pow_one _)) hR
  unfold predictableSq predictRef SCCube.PlacementSys.Qsum
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le
    (atRadius_nn hd Q ε h p x w η a c)) ?_ 2
  unfold SCCube.PlacementSys.load
  rw [Finset.mul_sum]
  refine sum_le_sum fun c _ => ?_
  unfold SCCube.PlacementSys.vw
  rw [mul_left_comm q₀]
  exact mul_le_mul_of_nonneg_left (hprice c) (Real.exp_pos _).le

theorem predict_price (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (h3 : P16K2.T3 hd ε h) (hE : 0 ≤ E₀)
    (hp : predictRef hd Q ε h p x w η a ≤ t₀ * E₀ / 16) :
    b₀ * Q₁ ≤ χ₀ * E₀ / 128 := by
  have hb : 0 ≤ b₀ := (by norm_num : (0:ℝ) ≤ 20).trans (twenty hd ε h)
  have h1 := mul_le_mul_of_nonneg_left ((predict_shrink hd Q ε h p x w η a hx hw).trans
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) hb
  have h2 := mul_le_mul_of_nonneg_right (P16K2Skeptic.load_le hd ε h h3) hE
  linarith only [h1,h2]

variable (H : Site' x → ℝ)
local notation "M₁" => (Split.discounted F₁ R₁ δ₀ H)
local notation "D₁" => (Split.discounted F₁ A₁ δ₀ H)
local notation "W₁" => (errorLog hd Q ε h p x w η a H)

def singleLog : ℝ := ∑ c ∈ N₁, Real.log (1 + M₁ c)

def heavyRef : ℝ := (∑ c ∈ U₁, D₁ c) + ∑ c ∈ C₁, D₁ c

theorem grouped_le (k : Γ₁ → Site' x) :
    (∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a H k i)) ≤ W₁ := by
  unfold errorLog
  rw [← sum_fiberwise _ k]
  exact sum_le_sum fun i _ => log_sum M₁
    (Split.discounted_nn F₁ R₁ δ₀ (atRadius_nn hd Q ε h p x w η a) H) _

/-- Retain the complete discount on the larger-radius side. In
particular the argument does not remove the discount on a dart. -/
lemma heavy_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) (S : Finset Γ₁)
    (hS : ∀ c ∈ S, c ∈ C₁ ∨ c ∈ U₁) :
    ∑ c ∈ S, Real.log (1 + M₁ c) ≤ q₀ ^ 2 * ∑ c ∈ S, D₁ c := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun c hc => (log_le
    (Split.discounted_nn F₁ R₁ δ₀ (atRadius_nn hd Q ε h p x w η a) H c)).trans ?_
  have he := V2CX.shrink_price hd Q ε h p x w η a hx hw c
  rw [V2CX.shrink,V2CX.retained,if_pos (hS c hc)] at he
  unfold Split.discounted
  rw [mul_left_comm (q₀ ^ 2),mul_left_comm (q₀ ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (Real.exp_pos _).le

theorem error_shrink (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    W₁ ≤ singleLog hd Q ε h p x w η a H + q₀ ^ 2 * heavyRef hd Q ε h p x w η a H := by
  let t (c : Γ₁) := Real.log (1 + M₁ c)
  have hp := optComp_sum_partition hd Q ε h p x w t
  rw [← sum_sdiff (subset_univ P₁)] at hp
  have hu := heavy_le hd Q ε h p x w η a H hx hw U₁ (fun _ h => Or.inr h)
  have hc := heavy_le hd Q ε h p x w η a H hx hw C₁ (fun _ h => Or.inl h)
  unfold errorLog singleLog heavyRef
  unfold t at hp
  linarith only [hp,hu,hc]

/-- Separate inputs, so a tube estimate for the predictable part may
be substituted for the reference-activity criterion. -/
theorem gas_price (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (h3 : P16K2.T3 hd ε h) (hE : 0 ≤ E₀)
    (hp : b₀ * Q₁ ≤ χ₀ * E₀ / 128)
    (hn : singleLog hd Q ε h p x w η a H ≤ χ₀ * E₀ / 400)
    (hr : heavyRef hd Q ε h p x w η a H ≤ 8 * t₀ * E₀) :
    b₀ * Q₁ + W₁ ≤ χ₀ * E₀ / 16 := by
  have h1 := (error_shrink hd Q ε h p x w η a H hx hw).trans
    (add_le_add hn (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))
  have h2 := mul_le_mul_of_nonneg_right (rate hd ε h h3) hE
  have h3' := mul_nonneg (D0.tolerance_pos hd ε h).1.le hE
  linarith only [hp,h1,h2,h3']

end Optional

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Budget
end
