import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K2_S
import CritFPTAS.CA1V2_P16K2_P1aS_cx
import CritFPTAS.CA1V2_P16K_P1b_cx

/-!
# Route S with the exact factor in the priority square

The proposed change to P4cS (CA1V2_P16K2_S.lean:318) is local to its
left side. Keep the factor from Copies.total_step (CA1V2_P16_Ties.lean:146)
at every site. This lets one exceptional stopped stretch cost the logarithm
of its squared load in the exponent. The component system, the signed
bound, the Schur constant and the two tube hypotheses are unchanged.

A further weakening P34paidS replaces P3bDS and P4logS together.
Its proof of sufficiency follows combination.md §§1 and 3. Apply the time-site
payment on disjoint placements before dropping any compatibility
constraints. Both the marked and the unmarked loads use the remaining
component weights. Theorem paid_of_kernel gives a sufficient condition using
P4R.sq_le_of_kernel. The analytic bound on those loads remains open.
The stop calculation testing the original bound is separate in
scratch/ca1v2-P16S_P4cS.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2S
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2
open Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

/-- Retain the exact peeling factors in R2 (combination.md:103–113). -/
def P4logS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ j, Real.log (1 + markedAtCS hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ^ 2) ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h *
        scoreE hd Q ε h p x w η a

private lemma log_sq_le (x : ℝ) : Real.log (1 + x ^ 2) ≤ x ^ 2 :=
  (Real.log_le_sub_one_of_pos (x := 1 + x ^ 2) (by positivity)).trans_eq (by ring)

theorem p4logS_of_p4cS (h4 : P4cS) : P4logS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine le_trans (sum_le_sum fun j _ => ?_)
    (h4 hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ)
  exact log_sq_le _

namespace LogPeel

/-- Exact multiplicative loss under successive deletions (CA1V2_P16_Ties.lean:145). -/
theorem total {ι : Type} [DecidableEq ι] [Fintype ι]
    (f : Finset ι → ℝ) (q : ι → Finset ι → ℝ)
    (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Copies.Peel f q) (U : Finset ι) :
    Copies.totalSq f U ≤ f ∅ ^ 2 * Real.exp (∑ j ∈ U, Real.log (1 + Copies.weight q j ^ 2)) := by
  induction U using Finset.induction_on with
  | empty => simp [Copies.totalSq]
  | @insert j U hj ih =>
    rw [sum_insert hj, Real.exp_add, Real.exp_log (by positivity), mul_left_comm]
    exact (Copies.total_step f q hf hq hp j U hj).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

section System

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
  {P : DirectedProblem V d} {w : Word d t}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Finset ι → ℂ}
  {R : Witness.Sig (permBare P w) → Copies.Key d t → Finset ι → ℂ} {δ : ℝ}
  (S : altCore.FineSys P w Z R δ)

/-- Sum the class prices with the allowed marks (CA1V2_P16_core.lean:303–325). -/
theorem mass_le {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (J : Finset (Fin t)) :
    Copies.mass P w K b J ≤ Real.exp E / B *
      altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (S.classes_le_cost hB hr K J D) (by positivity : 0 ≤ Real.exp E / B))
  rw [← mul_assoc, div_mul_cancel₀ _ hB.ne', Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  unfold Copies.contribution
  split_ifs
  · exact hsb k hk
  · rw [mul_zero]

/-- The empty-set cost uses R5. Only the logarithms enter the rest of the
square (CA1V2_P16_core.lean:331–390, CA1V2_P16_Point.lean:107–119). -/
theorem paired_le (hd : 2 ≤ d) (Q : Quadrature d m)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E l loss : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (hR5 : E + S.unmarked (B * r)⁻¹ ≤ l + loss / 2 + Real.log B)
    (hsq : ∑ j, Real.log (1 + S.markedAt (B * r)⁻¹ j ^ 2) ≤ loss) :
    Copies.paired P Q w K b ≤ Real.exp (2 * l + 2 * loss) := by
  let c := (B * r)⁻¹
  let f := altNamed.Polymer.cost S.pmk (S.pwt c) S.pcompat
  let q := altNamed.Polymer.charge S.pmk (S.pwt c)
  have hw := S.pwt_nonneg (show 0 ≤ c by unfold c; positivity)
  have hf : ∀ J, 0 ≤ f J := altNamed.Polymer.cost_nonneg hw
  have hq : ∀ j A, 0 ≤ q j A := altNamed.Polymer.charge_nonneg hw
  have hp : Copies.Peel f q := altNamed.Polymer.cost_peel hw
  have hs : Copies.totalSq f univ ≤ f ∅ ^ 2 * Real.exp loss := by
    refine (total f q hf hq hp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    simp_rw [q, altNamed.Polymer.charge_weight, S.markedAt_eq]
    exact hsq
  have hv : Real.exp E / B * f ∅ ≤ Real.exp (l + loss / 2) := by
    have hem : f ∅ ≤ Real.exp (S.unmarked c) := by
      rw [← S.unmarked_eq]
      exact altNamed.Polymer.cost_empty_le hw
    refine (mul_le_mul_of_nonneg_left hem (by positivity : 0 ≤ Real.exp E / B)).trans ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_le_iff₀ hB]
    simpa only [Real.exp_add (l + loss / 2), Real.exp_log hB] using Real.exp_le_exp.mpr hR5
  calc
    _ ≤ ∑ J ∈ (univ : Finset (Fin t)).powerset, Copies.mass P w K b J ^ 2 :=
      Copies.square_mass P w K b Q hd
    _ ≤ (Real.exp E / B) ^ 2 * Copies.totalSq f univ := by
      rw [Copies.totalSq, Finset.mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun k _ => Copies.c_nonneg P w b J k)
        (mass_le S hB hr K D b hsb J) 2
    _ ≤ (Real.exp E / B) ^ 2 * (f ∅ ^ 2 * Real.exp loss) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ Real.exp (l + loss / 2) ^ 2 * Real.exp loss := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) (hf _)) hv 2) (Real.exp_pos _).le
    _ = _ := by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Transfer unused budget between the empty contribution and the square
without weakening either estimate separately. -/
theorem paired_of_sum (hd : 2 ≤ d) (Q : Quadrature d m)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E l loss : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (hs : 2 * (E + S.unmarked (B * r)⁻¹) +
        ∑ j, Real.log (1 + S.markedAt (B * r)⁻¹ j ^ 2) ≤
      2 * (l + loss + Real.log B)) :
    Copies.paired P Q w K b ≤ Real.exp (2 * l + 2 * loss) := by
  let q := ∑ j, Real.log (1 + S.markedAt (B * r)⁻¹ j ^ 2)
  have hR5 : E + S.unmarked (B * r)⁻¹ ≤ (l + loss - q) + q / 2 + Real.log B := by
    unfold q
    linarith only [hs]
  exact (paired_le S hd Q hB hr K D b hsb hR5 le_rfl).trans_eq (by congr 1; ring)

end System
end LogPeel

namespace SitePayment

/-- Disjointness is needed only for configurations in the image of the P1
decomposition. The larger class used in the polymer sum can have overlaps. -/
theorem pay_once {α ι : Type} [DecidableEq ι] [Fintype ι] (s : Finset α)
    (F : α → Finset ι) (W : α → ℝ) (hW : ∀ i, 0 ≤ W i)
    (H : ι → ℝ) (hH : ∀ j, 0 ≤ H j) (hdj : (s : Set α).PairwiseDisjoint F) :
    Real.exp (-(∑ j, H j)) * (∏ i ∈ s, W i) ≤
      ∏ i ∈ s, (Real.exp (-(∑ j ∈ F i, H j)) * W i) := by
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← sum_biUnion hdj]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun j _ _ => hH j))) (prod_nonneg fun i _ => hW i)

/-- The inequality in combination.md §1 for an individual directional
factor. The coefficient is independent of the size of the stop. -/
theorem one_add_le {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    1 + x ≤ (1 + (4 * ξ)⁻¹) * Real.exp (ξ * x ^ 2) := by
  have h : x - ξ * x ^ 2 ≤ (4 * ξ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2 * ξ * x - 1)]
  have ht := Real.add_one_le_exp (ξ * x ^ 2)
  have hp : 1 ≤ Real.exp (ξ * x ^ 2) := Real.one_le_exp (by positivity)
  rw [add_mul, one_mul]
  linarith only [h, ht, le_mul_of_one_le_right (by positivity : 0 ≤ (4 * ξ)⁻¹) hp]

/-- Remove products on the occupied sites of one component. A constant
is spent only for sites in L, with no cost for the rest of the footprint. -/
theorem strip {ι : Type} {ξ : ℝ} (hξ : 0 < ξ)
    (X : ι → ℝ) (hX : ∀ j, 0 ≤ X j) (L T : Finset ι) (hL : L ⊆ T)
    {A W : ℝ} (hA : 0 ≤ A) (hw : W ≤ A * ∏ j ∈ L, (1 + X j)) :
    Real.exp (-(∑ j ∈ T, ξ * X j ^ 2)) * W ≤ A * (1 + (4 * ξ)⁻¹) ^ L.card := by
  have hs : (∑ j ∈ L, ξ * X j ^ 2) ≤ ∑ j ∈ T, ξ * X j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hL fun _ _ _ => by positivity
  have hp := prod_le_prod₀ (s := L) (fun j _ => add_nonneg zero_le_one (hX j))
    (fun j _ => one_add_le hξ (X j))
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum] at hp
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine (hw.trans (mul_le_mul_of_nonneg_left hp hA)).trans ?_
  rw [← mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)

section Weights
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
  (H : Fin (x.t + 1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "F₀" => (fp hd Q ε h p x w)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "R₀" => (restrictS hd Q ε h p x w η a u z v θ)
local notation "W₀" => (WCS hd Q ε h p x w η a u z v θ)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "δ₀" => (δK hd ε h)

/-- Divide by the price of the time footprint, retaining the support
exponential on both kinds of sites. -/
def weight (γ : Ω₀) :=
  Real.exp (-(∑ j ∈ F₀ γ.1, H j)) * W₀ γ

local notation "W₁" => (weight hd Q ε h p x w η a u z v θ H)

theorem weight_nonneg (γ : Ω₀) : 0 ≤ W₁ γ :=
  mul_nonneg (Real.exp_pos _).le (WCS_nonneg ..)

def emptyLoad : ℝ :=
  ∑ γ : Ω₀, if singlesC hd Q ε h p x w γ = ∅ then
    W₁ γ * c₀ ^ (sigC hd Q ε h p x w γ).card else 0

def markedLoad (j : Fin x.t) : ℝ :=
  ∑ γ : Ω₀, ∑ A : Finset (Fin x.t),
    if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
      W₁ γ * c₀ ^ (sigC hd Q ε h p x w γ).card else 0

theorem markedLoad_nonneg (j : Fin x.t) :
    0 ≤ markedLoad hd Q ε h p x w η a u z v θ H j := by
  refine sum_nonneg fun γ _ => sum_nonneg fun A _ => ?_
  split
  · exact mul_nonneg (weight_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  · exact le_rfl

theorem emptyLoad_nonneg : 0 ≤ emptyLoad hd Q ε h p x w η a u z v θ H := by
  refine sum_nonneg fun γ _ => ?_
  split
  · exact mul_nonneg (weight_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  · exact le_rfl

/-- Even spending the whole time budget at a single mark can only
reduce that mark's load by the exponential of the budget. -/
theorem markedLoad_lower (hH : ∀ i, 0 ≤ H i) (j : Fin x.t) :
    Real.exp (-(∑ i, H i)) * markedAtCS hd Q ε h p x w η a u z v θ c₀ j ≤
      markedLoad hd Q ε h p x w η a u z v θ H j := by
  unfold markedAtCS markedLoad
  rw [Finset.mul_sum]
  refine sum_le_sum fun γ _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun A _ => ?_
  split
  · unfold weight
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => hH i)))
      (mul_nonneg (WCS_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _))
  · rw [mul_zero]

theorem marked_sq_le (hH : ∀ i, 0 ≤ H i) (j : Fin x.t) :
    markedAtCS hd Q ε h p x w η a u z v θ c₀ j ^ 2 ≤
      Real.exp (∑ i, H i) ^ 2 * markedLoad hd Q ε h p x w η a u z v θ H j ^ 2 := by
  have he := markedLoad_lower hd Q ε h p x w η a u z v θ H hH j
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at he
  rw [← mul_pow]
  refine pow_le_pow_left₀ ?_ he 2
  refine sum_nonneg fun γ _ => sum_nonneg fun A _ => ?_
  split
  · exact mul_nonneg (WCS_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _)
  · exact le_rfl

private lemma log_mono_sq {s b y : ℝ} (hs : 0 ≤ s)
    (hy : y ^ 2 ≤ Real.exp s ^ 2 * b ^ 2) :
    Real.log (1 + y ^ 2) ≤ 2 * s + Real.log (1 + b ^ 2) := by
  have he : 1 + y ^ 2 ≤ Real.exp s ^ 2 * (1 + b ^ 2) := by
    rw [mul_add, mul_one]
    exact add_le_add (one_le_pow₀ (Real.one_le_exp hs)) hy
  refine (Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) he).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    Nat.cast_ofNat]

/-- A necessary test for any proposed payment. In the joint estimate
one can allow a large load at one site, but its logarithm must already
fit in the right side of the estimate before any prices are chosen. -/
theorem single_log_le (hH : ∀ i, 0 ≤ H i) (j : Fin x.t) :
    Real.log (1 + markedAtCS hd Q ε h p x w η a u z v θ c₀ j ^ 2) ≤
      2 * ((∑ i, H i) + emptyLoad hd Q ε h p x w η a u z v θ H) +
        ∑ i, Real.log (1 + markedLoad hd Q ε h p x w η a u z v θ H i ^ 2) := by
  let M := markedLoad hd Q ε h p x w η a u z v θ H
  refine (log_mono_sq (sum_nonneg fun i _ => hH i)
    (marked_sq_le hd Q ε h p x w η a u z v θ H hH j)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (emptyLoad_nonneg hd Q ε h p x w η a u z v θ H)) (by norm_num))
    (single_le_sum (f := fun i => Real.log (1 + M i ^ 2))
      (fun i _ => Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (mem_univ j))

/-- Scale a whole class by the same amount, independently of how many
of its sites are occupied. This keeps the existing FineSys interface. -/
def scaled (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (U : Finset (altAgy.Site' x)) :=
  (Real.exp (-(∑ j, H j)) : ℂ) * R₀ D k U

local notation "R₁" => (scaled hd Q ε h p x w η a u z v θ H)

theorem cost_scaled (hZ : Z₀ ∅ = 1) (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost Z₀ (R₁ D k) δ₀ =
      Real.exp (-(∑ j, H j)) * Connected.cost Z₀ (R₀ D k) δ₀ := by
  unfold scaled
  rw [altAgy.DartHardCore.cost_smul Z₀ _ hZ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

open P22.K.A22 in
private theorem wallSplit : P1.WallSplit :=
  SplitCX.wallSplit_of_delete (CX.deleteWall_of_wallOnly
    (CX.wallOnly_of_path (CX.wallPath_of_script CX.wallMoves CX.wallGroup)))

/-- Scale before passing to clsC. Only the actual decomposition has
pairwise disjoint time footprints. See combination.md, §1. -/
theorem dom (hH : ∀ j, 0 ≤ H j) (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost Z₀ (R₁ D k) δ₀ ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, W₁ γ := by
  have hZ := optionalS_empty hd Q ε h p x w η a u z v θ hx hw
  have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fpS hd Q ε h p x w)
      (Fibre.raw hd Q ε h p x w η a u z v θ) (fun _ => Z₀) (R₀ D k) := fun S =>
    p1aS_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
  choose F hF using wallSplit hd Q ε h p x hx ht hn w hw hm
  let dec := P1.dec hd Q ε h p x w hx hw θ F
  have hi : Set.InjOn dec (reqIdx hd Q ε h p x w D k) := by
    intro i hi j hj he
    exact P1.dec_inj hd Q ε h p x w hx hw θ hF (mem_filter.mp hi).2.2.2
      (mem_filter.mp hj).2.2.2 he
  have hmem : ∀ i ∈ reqIdx hd Q ε h p x w D k, dec i ∈ clsC hd Q ε h p x w D k := by
    intro i hi
    obtain ⟨_, hk, hs, hpure⟩ := mem_filter.mp hi
    exact P1.dec_mem_clsC hd Q ε h p x w hx hw θ hF i hpure D k hk hs
  rw [cost_scaled hd Q ε h p x w η a u z v θ H hZ]
  refine (mul_le_mul_of_nonneg_left (cost_le_condCost hZ hA δ₀) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum fun i hreq => ?_).trans
    (sum_le_of_injOn hi hmem (fun ρ _ => prod_nonneg fun γ _ => weight_nonneg ..))
  have hp := (mem_filter.mp hreq).2.2.2
  have hdj : ((dec i) : Set Ω₀).PairwiseDisjoint (fun γ => F₀ γ.1) := by
    intro γ hγ γ' hγ' he
    have hcomp := P1.dec_comp hd Q ε h p x w hx hw θ hF i hp
    exact P1.comps_disjoint (hcomp γ hγ) (hcomp γ' hγ')
      (P1.dec_fpne hd Q ε h p x w hx hw θ hF i hp γ hγ γ' hγ' he)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (pay_once (dec i) (fun γ => F₀ γ.1) W₀ (WCS_nonneg hd Q ε h p x w η a u z v θ) H hH hdj)
  rw [altOpusPI.Decomp.cost_self _ hZ, mul_one]
  obtain ⟨hf,hdt⟩ := P1.dec_cards hd Q ε h p x w hx hw θ hF i hp
  have hc : (fpS hd Q ε h p x w i).card ≤
      ∑ γ ∈ dec i, (fpS hd Q ε h p x w γ.1).card := by
    unfold fpS
    simp only [card_footprint', sum_add_distrib]
    exact Nat.add_le_add hf hdt
  unfold WCS
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  refine mul_le_mul (P1.dec_weight hd Q ε h p x w hx hw θ hF i hp η a u z v)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (δK_pos hd ε h).le))
    (Real.exp_pos _).le (prod_nonneg fun γ _ => norm_nonneg _)
  exact_mod_cast hc

/-- The normalized component system uses the same marks, keys and classes
as sysOfS. Only W and the domination proof change. -/
def system (hH : ∀ j, 0 ≤ H j) (hx : OK (L₀).K ε p x)
    (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    altCore.FineSys x.P w Z₀ R₁ δ₀ where
  Γ := Comp hd Q ε h p x w
  marks := marksC hd Q ε h p x w
  singles := singlesC hd Q ε h p x w
  sig := sigC hd Q ε h p x w
  W := W₁
  W_nonneg := weight_nonneg hd Q ε h p x w η a u z v θ H
  singles_sub := by
    intro γ j hj
    simp only [singlesC, marksC, mem_filter, mem_univ, true_and] at hj ⊢
    intro he
    rw [he] at hj
    simp at hj
  cls := clsC hd Q ε h p x w
  cls_sep := fun _ _ _ hρ γ hγ γ' hγ' hne => (mem_filter.mp hρ).2.1 γ hγ γ' hγ' hne
  cls_sig := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.1
  cls_allows := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.2.2
  cls_key := fun _ _ _ _ hρ hρ' =>
    (mem_filter.mp hρ).2.2.2.1.trans (mem_filter.mp hρ').2.2.2.1.symm
  dom := dom hd Q ε h p x w η a u z v θ H hH hx ht hn hw hm hη

/-- Restore the global payment once, in the signed bound. -/
theorem signed (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (Connected.exponent Z₀ δ₀ + ∑ j, H j) *
        (Connected.cost Z₀ (R₁ D k) δ₀ /
          Witness.wt (permBare x.P w) (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)) D) := by
  rw [cost_scaled hd Q ε h p x w η a u z v θ H
    (optionalS_empty hd Q ε h p x w η a u z v θ hx hw), Real.exp_add,
    mul_div_assoc, mul_assoc, ← mul_assoc (Real.exp (∑ j, H j)), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  exact signedS_bound hd Q ε h p x w η a u z v θ hx hw (δK_pos hd ε h) D k

end Weights
end SitePayment

/-- Joint replacement for the two required-component estimates.
H is chosen for each fixed word, environment and priority colouring.
There is only one payment for each time site, even if several eligible
marks lie on the same component. -/
def P34paidS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ H : Fin (x.t + 1) → ℝ, (∀ j, 0 ≤ H j) ∧
    2 * ((∑ j, H j) + SitePayment.emptyLoad hd Q ε h p x w η a u z v θ H) +
      (∑ j, Real.log (1 + SitePayment.markedLoad hd Q ε h p x w η a u z v θ H j ^ 2)) ≤
        3 * ((D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a) / 2 +
          2 * Real.log (D0.base0 hd ε h)

/-- A sufficient pointwise estimate in the notation of P4R.KernelAt.
In addition to the usual class-1 envelope and word kernel, choose prices
that can be paid for together with the normalized unmarked load. -/
def P34kernelS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ H : Fin (x.t + 1) → ℝ, (∀ j, 0 ≤ H j) ∧
    (∑ j, H j) + SitePayment.emptyLoad hd Q ε h p x w η a u z v θ H ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 +
        Real.log (D0.base0 hd ε h) ∧
  ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
    (∀ j, SitePayment.markedLoad hd Q ε h p x w η a u z v θ H j ≤
      (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
        altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu * b j) ∧
    ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ altAgyR2.G_R2 hd ε * (k + 1) + l then
      altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu *
        ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
          altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0

/-- The Schur constant and the tube in the kernel step do not change. -/
theorem paid_of_kernel (hk : P34kernelS) : P34paidS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨H,hH,he,b,hb,ch,hM,hch⟩ :=
    hk hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine ⟨H,hH,?_⟩
  have hs := P4R.sq_le_of_kernel hd Q ε h p x (altOpusPI.C_PI_pos hd ε h).le ht hw η a hb ch
    _ (SitePayment.markedLoad_nonneg hd Q ε h p x w η a u z v θ H) hM hch
  have hχ : 2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h ≤
      (D0.tolerance hd ε h).χ :=
    altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) h2 (C := altOpusPI.C_PI hd ε h)
  have hq := hs.trans (mul_le_mul_of_nonneg_right hχ (P4R.scoreE_nonneg hd Q ε h p x w η a))
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
    ((sum_le_sum fun j _ => log_sq_le (SitePayment.markedLoad hd Q ε h p x w η a u z v θ H j)).trans hq)).trans_eq ?_
  ring

/-- Pay for disjoint time footprints before separating the polymer
contributions. The optional part uses exactly the original Doob estimate. -/
theorem kbdGoal_of_v2S_paid_cx
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h3a : P3aDS) (h34 : P34paidS) : P16.KbdGoal := by
  intro d m hd Q ε h p x hx
  change KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
    (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB x.n x.T
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    have h2 := hT2 hd ε h
    have h3 := hT3 hd ε h
    obtain ⟨G, hb, hg⟩ := h3a hd Q ε h p x h2 h3 hx (lt_of_not_ge ht)
      (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    let r : Input hd Q ε h p x := fun q a _ _ _ => hedge (P16K.P3.condPot x.t (G q a))
    let f := altAgy.euStatic hd Q ε h p x
    have hf := altAgy.euStatic_nonneg hd Q ε h p x
    have hp := altAgy.euStatic_paid hd Q ε h p x (by omega)
    apply altAgyR2.square_of_live_charge_indep hd Q ε h p x hx
      (data hd Q ε h p x f r hf hp) hu hz hv
    intro w η a hw hmask
    refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hmask⟩ η a, fun hl hη θ D => ?_⟩
    obtain ⟨H, hH, hj⟩ := h34 hd Q ε h p x h2 h3 hx (lt_of_not_ge ht) (lt_of_not_ge hn)
      u hu' hu z hz' hz v hv w hl hmask η hη a θ
    let S := SitePayment.system hd Q ε h p x w η a u z v θ H hH hx
      (lt_of_not_ge ht) (lt_of_not_ge hn) hl hmask hη
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    rw [mul_assoc 2 (D0.tolerance hd ε h).χ]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
    refine LogPeel.paired_of_sum S hd Q hB hρ (Copies.names hd Q ε h p x w) D _
      (E := Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) + ∑ j, H j)
      (fun k _ => SitePayment.signed hd Q ε h p x w η a u z v θ H hx hl D k) ?_
    change 2 * (Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        (∑ j, H j) + SitePayment.emptyLoad hd Q ε h p x w η a u z v θ H) +
      (∑ j, Real.log (1 + SitePayment.markedLoad hd Q ε h p x w η a u z v θ H j ^ 2)) ≤
        2 * (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a + Real.log (D0.base0 hd ε h))
    have hgood : Good x w := ⟨x.P.sdl_bareLive_of_live w hl, hmask⟩
    have hb' : ∀ b, Good x b →
        variation (r (Score.view hd Q ε h p x η) a u z v) b ≤
          allowance hd Q ε h p x f (Score.view hd Q ε h p x η) a b :=
      fun b hgb => (changes_bound _ hd b).trans (hb η hη a b hgb)
    have hlin := P16K.P3.linear_play_eq hd Q ε h p x f r
      (Score.view hd Q ε h p x η) a u z v hb' w hgood
    have he : G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) =
        linear (r (Score.view hd Q ε h p x η) a u z v) w +
          P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] :=
      P16K.P3.linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
    have h1 := hg w hl hmask η hη a θ
    rw [hlin]
    linarith only [h1, he, hj]
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

/-- Taking a zero price recovers the logarithmic variant of the
separate bounds, so the joint estimate is a weakening. -/
theorem paid_of_log (h3b : P3bDS) (h4 : P4logS) : P34paidS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have he := h3b hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hs := h4 hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hχ : 2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h ≤
      (D0.tolerance hd ε h).χ :=
    altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) h2 (C := altOpusPI.C_PI hd ε h)
  have hq := hs.trans (mul_le_mul_of_nonneg_right hχ (P4R.scoreE_nonneg hd Q ε h p x w η a))
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
  simp only [SitePayment.emptyLoad, SitePayment.markedLoad, SitePayment.weight,
    sum_const_zero, neg_zero, Real.exp_zero, one_mul, zero_add]
  unfold unmarkedCS at he
  unfold markedAtCS at hq
  linarith only [he, hq]

/-- Route S with P4logS replacing P4cS. The disjointness and splitting
hypotheses are discharged by the two existing P1 proofs. -/
theorem kbdGoal_of_v2S_log_cx
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h3a : P3aDS) (h3b : P3bDS) (h4 : P4logS) : P16.KbdGoal :=
  kbdGoal_of_v2S_paid_cx hT2 hT3 h3a (paid_of_log h3b h4)

end CritFPTAS.CA1V2J.P16.P16K2S
end
