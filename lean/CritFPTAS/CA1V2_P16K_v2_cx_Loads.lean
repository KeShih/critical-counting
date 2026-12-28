import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_alt_agy_OptShort
import CritFPTAS.CA1V2_P16K_v2_cx_Markers
import CritFPTAS.CA1V2_P16K_v2_cx_Base

/-!
# Local estimates for the B21 charge

The input is a nonnegative, possibly vanishing, error score at each site.
For an erroneous component it suffices to exhibit a single erroneous
incidence, after normalizing the other incidences. The Schur kernel
transports the remaining weights to time and dart sites together. Its
tests are on rows and columns before taking the square (combination.md
§§1.1–2). The result is uniform in the choice of the nonnegative B26 score.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical altAgy altAgy.W2 P3acx
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option autoImplicit false

namespace Markers
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

omit [DecidableEq ι] in
/-- No lower bound is needed on a numerical error. -/
theorem lift_scores (L : ι → ℝ) {e : ℝ} (he : 0 < e) (hL : ∑ i, L i ^ 2 ≤ e / 2) :
    ∃ H : ι → ℝ, (∀ i, 0 < H i) ∧ (∀ i, L i ≤ H i) ∧ ∑ i, H i ^ 2 ≤ e := by
  let n : ℝ := Fintype.card ι
  let s := e / 2 / (n+1)
  have hs : 0 < s := by unfold s n; positivity
  let H (i : ι) := Real.sqrt (L i ^ 2 + s)
  have hh (i : ι) : H i ^ 2 = L i ^ 2 + s := Real.sq_sqrt (by positivity)
  have hpos (i : ι) : 0 < H i := Real.sqrt_pos.mpr (by positivity)
  refine ⟨H, hpos, fun i => le_of_sq_le_sq ?_ (hpos i).le, ?_⟩
  · rw [hh]
    linarith only [hs]
  · simp_rw [hh, sum_add_distrib]
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hmul : s * (n+1) = e/2 := div_mul_cancel₀ _ (by unfold n; positivity)
    change _ + n * s ≤ _
    linarith only [hmul, hL, hs]

variable (F : γ → Finset ι) (hne : ∀ c, (F c).Nonempty) (bad : γ → Prop)
    (L : ι → ℝ) (r p : γ → ℝ)

/-- The chosen incidence pays first power, all the others pay their
normalizing factors. A clean component keeps its full price. -/
def Incidences : Prop :=
  ∀ c, if bad c then ∃ i ∈ F c, r c ≤ p c * (omitScale F L i c * L i)
    else r c ≤ p c

include hne in
theorem incidence_le (hp : ∀ c, 0 ≤ p c) (hi : Incidences F bad L r p)
    (H : ι → ℝ) (hH : ∀ i, 0 < H i) (hLH : ∀ i, L i ≤ H i) (c : γ) :
    price F bad H r c ≤ p c := by
  have hc := hi c
  by_cases hb : bad c
  · rw [if_pos hb] at hc
    obtain ⟨i,hic,hi'⟩ := hc
    rw [price, if_pos hb, ← div_mul_eq_div_div, div_le_iff₀
      (mul_pos (scale_pos F H c) (gain_pos F hne H hH c))]
    exact hi'.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hLH i) (omit_pos F L i c).le).trans
        (compensate F L H hH hLH c i hic)) (hp c))
  · simpa only [price, if_neg hb] using hc

theorem load_comparison (hr : ∀ c, 0 ≤ r c) (hp : ∀ c, 0 ≤ p c)
    (hi : Incidences F bad L r p) (H : ι → ℝ) (hH : ∀ i, 0 < H i)
    (hLH : ∀ i, L i ≤ H i) (δ : ℝ) (i : ι) :
    0 ≤ (sys F hne).load δ (price F bad H r) univ i ∧
      (sys F hne).load δ (price F bad H r) univ i ≤
        ∑ c ∈ univ.filter (fun c => i ∈ F c), Real.exp (δ * (F c).card) * p c := by
  constructor
  · refine sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le ?_
    unfold price
    split
    · exact div_nonneg (div_nonneg (hr c) (scale_pos F H c).le) (gain_pos F hne H hH c).le
    · exact hr c
  · exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
      (incidence_le F hne bad L r p hp hi H hH hLH c) (Real.exp_pos _).le

end Markers

section Load
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "rA" => (Exists.choose (D0.activity hd ε h))
local notation "C₀" => (D0.envelope hd ε h)

/-- Route a nonnegative price to a terminal or to a distinguished
position on a cycle. The carrier index may include a shape or offset. -/
def Routing {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (F : γ → Finset ι) (p : γ → ℝ) (E : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (J : γ → κ) (W : κ → ℝ) (K : ι → κ → ℝ) (A B : ℝ),
    0 ≤ A ∧ 0 ≤ B ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, 0 ≤ W j) ∧
    (∀ i, ∑ j, K i j ≤ A) ∧ (∀ j, ∑ i, K i j ≤ B) ∧
    (∑ j, W j ^ 2) ≤ C₀ * E ∧
    D0.reference hd ε h τ₀ * Real.sqrt (A * B * C₀) ≤ C₀ ∧
    ∀ i j, (∑ c ∈ univ.filter (fun c => i ∈ F c ∧ J c = j),
      Real.exp (δK hd ε h * (F c).card) * p c) ≤ r₀ * (K i j * W j)

theorem routed {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {F : γ → Finset ι} {p : γ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hR : Routing hd ε h F p E) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ ∑ c ∈ univ.filter (fun c => i ∈ F c),
      Real.exp (δK hd ε h * (F c).card) * p c) :
    (∑ i, q i ^ 2) ≤ squareRate hd ε h * E / 4 := by
  obtain ⟨κ,tκ,J,W,K,A,B,hA,hB,hK,hW,hrow,hcol,hWsq,hAB,hdm⟩ := hR
  let U i := rA * ∑ j, K i j * W j
  have ha := (D0.activity hd ε h).choose_spec.1
  have hu (i) : 0 ≤ U i := mul_nonneg ha.le (sum_nonneg fun j _ => mul_nonneg (hK i j) (hW j))
  have hs := (actGood_schur_loads hd ε h U K W hu hA hB hE hK hW hrow hcol
    (fun _ => le_rfl) hWsq hAB).1
  have ht := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hq' (i) : q i ≤ r₀ / rA * U i := by
    unfold U
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne', Finset.mul_sum]
    refine (hq i).2.trans ?_
    rw [← sum_fiberwise _ J]
    refine sum_le_sum fun j _ => ?_
    rw [filter_filter]
    exact hdm i j
  calc
    _ ≤ ∑ i, (r₀ / rA * U i) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (hq i).1 (hq' i) 2
    _ = (r₀ / rA) ^ 2 * ∑ i, U i ^ 2 := by simp_rw [mul_pow, Finset.mul_sum]
    _ ≤ (r₀ / rA) ^ 2 * ((τ₀).ξ30 / 9 * E) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := by
      unfold squareRate
      rw [mul_assoc ((r₀ / rA)^2) (1 + (τ₀).ξ30), mul_div_assoc ((r₀ / rA)^2) ((1 + (τ₀).ξ30) * E)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith only [hE, mul_nonneg ht.le hE]

end Load

section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (sites hd Q ε h p x w)
local notation "N₀" => (correction hd Q ε h p x w)
local notation "R₀" => (atRadius hd Q ε h p x w η a)

def principalSq (H : Site' x → ℝ) : ℝ :=
  (Markers.sys F₀ (occupied hd Q ε h p x w)).Qsum (δK hd ε h)
    (Markers.price F₀ N₀ H R₀) univ

theorem principal_delete {u : U3} {z : ℂ}
    (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) (H : Site' x → ℝ) (hH : ∀ i, 0 < H i)
    (Y : Finset (Site' x)) :
    ‖optional' hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp ((principalSum hd Q ε h p x w η a u z).re +
        (SCCube.b20C (δK hd ε h) + 1) * principalSq hd Q ε h p x w η a H + 2 * ∑ i, H i ^ 2) *
      Real.exp (δK hd ε h * Y.card) := by
  have ho : cutOptW hd Q ε h p x w η a u z v θ =
      cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) :=
    funext (order_free hd Q ε h p x w η a u z v θ)
  unfold principalSum
  rw [← ho]
  exact Markers.bound F₀ (occupied hd Q ε h p x w) N₀ H hH
    (cutOptW hd Q ε h p x w η a u z v θ) R₀
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) Y

/-- Only one numerical incidence is distinguished per erroneous component. -/
def LocalLoads (E : ℝ) : Prop :=
  ∃ (L : Site' x → ℝ) (P : Γ → ℝ), (∀ c, 0 ≤ P c) ∧
    (∑ i, L i ^ 2) ≤ (τ₀).χ * E / 128 ∧ Markers.Incidences F₀ N₀ L R₀ P ∧
    (∑ i, (∑ c ∈ univ.filter (fun c => i ∈ F₀ c),
      Real.exp (δK hd ε h * (F₀ c).card) * P c) ^ 2) ≤ squareRate hd ε h * E / 4

theorem from_local {E : ℝ} (hE : 0 < E) (hl : LocalLoads hd Q ε h p x w η a E) :
    ∃ H : Site' x → ℝ, (∀ i, 0 < H i) ∧
    principalSq hd Q ε h p x w η a H ≤ squareRate hd ε h * E / 4 ∧
    (∑ i, H i ^ 2) ≤ (τ₀).χ * E / 64 := by
  obtain ⟨L,P,hp,hL,hi,hR⟩ := hl
  have he := (D0.tolerance_pos hd ε h).1
  obtain ⟨H,hH,hLH,hcost⟩ := Markers.lift_scores L
    (show 0 < (τ₀).χ * E / 64 by positivity) (by linarith only [hL])
  have hr (c : Γ) : 0 ≤ R₀ c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  refine ⟨H,hH,le_trans ?_ hR,hcost⟩
  refine sum_le_sum fun i _ => ?_
  have hc := Markers.load_comparison F₀ (occupied hd Q ε h p x w)
    N₀ L R₀ P hr hp hi H hH hLH (δK hd ε h) i
  exact pow_le_pow_left₀ hc.1 hc.2 2

/-! ## Paying the retained powers of activity

At the reference activity a single, unmarked scalar can have degree one.
The short and multi-part components and all singleton U4 changes have
degree at least two. In particular every occurrence carrying a dart
retains the extra power. -/

def retained (c : Γ) : ℕ :=
  if c ∈ shortOrMultiOptComps hd Q ε h p x w ∨ c ∈ u4EOptComps hd Q ε h p x w then 2 else 1

theorem retained_le (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (c : Γ) :
    retained hd Q ε h p x w c ≤ degTotal (D8.uGrade c.1.1.2) := by
  unfold retained
  split
  next hc =>
    rcases hc with hc | hc
    · exact shortOrMultiOptComps_degree_ge_two hd Q ε h p x hx hw hc
    · exact u4EOptComps_degree_ge_two hd Q ε h p x hx hw hc
  next =>
    have hc : c.1.1.2 ∈ D8.placements (plan hd Q ε h) p x w := by
      rw [← P21.Occurrence.placed_map (plan hd Q ε h) p x w]
      exact List.mem_map.mpr ⟨_, c.1.2, rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    rw [← hi]
    exact degree_pos hd Q ε h p x w hx hw i (by rw [hi]; exact c.2.2.1)

theorem retained_dart (c : Γ) (q : D8.Dart x) (hq : Sum.inr q ∈ F₀ c) :
    retained hd Q ε h p x w c = 2 := by
  apply if_pos
  left
  refine mem_filter.mpr ⟨mem_univ _,Or.inl ?_⟩
  have hl : c.1.1.2.length ≠ 0 := fun he => c.2.2.1 (List.length_eq_zero_iff.mp he)
  by_contra! hn
  have hdart := cutOptQ_eq_empty_of_length_one hd Q ε h p x w c (by omega)
  have hmem : q ∈ cutOptQ hd Q ε h p x w c := by
    rw [sites, footprint'_eq_union] at hq
    simpa [cutOptQ] using hq
  rw [hdart] at hmem
  exact notMem_empty _ hmem

local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)

def beforeShrink (c : Γ) : ℝ :=
  a₀ ^ degTotal (D8.uGrade c.1.1.2) * Real.exp (plan hd Q ε h).K.ν ^ D8.zGrade c.1.1.2 *
    ‖cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) c‖

def shrink (c : Γ) := (r₀ / a₀) ^ retained hd Q ε h p x w c

private lemma retain_powers {r a : ℝ} (ha : 0 < a) (hr : 0 < r/a) (hr' : r/a ≤ 1)
    {n k : ℕ} (hk : k ≤ n) {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    r ^ n * z * w ≤ (r/a)^k * (a^n * z * w) := by
  have hs := pow_le_pow_of_le_one hr.le hr' hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (show 0 ≤ a^n * z * w by positivity))
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']

theorem shrink_price (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (c : Γ) :
    R₀ c ≤ shrink hd Q ε h p x w c * beforeShrink hd Q ε h p x w η a c := by
  have ha := (D0.activity hd ε h).choose_spec.1
  obtain ⟨hr,hr'⟩ := tube_div_act_range hd ε h
  exact retain_powers ha hr hr' (retained_le hd Q ε h p x w hx hw c)
    (pow_nonneg (Real.exp_pos _).le _) (norm_nonneg _)

def ReferenceLoads (E : ℝ) : Prop :=
  ∃ (L : Site' x → ℝ) (P : Γ → ℝ), (∀ c, 0 ≤ P c) ∧
    (∑ i, L i ^ 2) ≤ (τ₀).χ * E / 128 ∧
    Markers.Incidences F₀ N₀ L (beforeShrink hd Q ε h p x w η a) P ∧
    Routing hd ε h F₀ (fun c => shrink hd Q ε h p x w c * P c) E

theorem local_of_reference (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {E : ℝ} (hE : 0 ≤ E) (hR : ReferenceLoads hd Q ε h p x w η a E) :
    LocalLoads hd Q ε h p x w η a E := by
  obtain ⟨L,P,hp,hL,hi,hr⟩ := hR
  have hn (c : Γ) : 0 ≤ shrink hd Q ε h p x w c :=
    pow_nonneg (tube_div_act_range hd ε h).1.le _
  refine ⟨L,_,fun c => mul_nonneg (hn c) (hp c),hL,?_,routed hd ε h hE hr _ ?_⟩
  case refine_2 =>
    exact fun i => ⟨sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (hn c) (hp c)), le_rfl⟩
  intro c
  have hs := shrink_price hd Q ε h p x w η a hx hw c
  specialize hi c
  by_cases hb : N₀ c
  · rw [if_pos hb] at hi ⊢
    obtain ⟨i,hic,hi⟩ := hi
    exact ⟨i,hic,hs.trans ((mul_le_mul_of_nonneg_left hi (hn c)).trans_eq
      (mul_assoc _ _ _).symm)⟩
  · rw [if_neg hb] at hi ⊢
    exact hs.trans (mul_le_mul_of_nonneg_left hi (hn c))

end Concrete
end CritFPTAS.CA1V2J.P16.P16K.V2CX
