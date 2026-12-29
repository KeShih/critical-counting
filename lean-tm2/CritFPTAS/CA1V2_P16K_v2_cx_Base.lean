import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P1a_cx
import CritFPTAS.CA1V2_P16K_P1b_cx
import CritFPTAS.CA1V2_P16K_P2
import CritFPTAS.CA1V2_P16K2_S
import CritFPTAS.CA1V2_P16K2_T3
import CritFPTAS.CA1V2_P16_alt_agy_SiteGas

/-!
# P16v2cx. Required families and the time and dart gas

The certificate uses the actual D8 lists. P1a is needed only at the full set.
The complement in the disjoint sum of the time and dart sites implements
both deletions at once. Thus even a large dart load enters B20 quadratically.
P1b gives a second upper bound by products of individual component prices.

We keep the required families intact in M2. An extra delivery can meet a
reader whose stop is already certain. Treating the resulting read link as
an independent new component can charge all subsets of the extra deliveries
in a single linear load. Instead the first copy and the second copy retain
their own compatible placements. Only their allowed priority sets must agree.

The original sufficient tests are FirstOrder, JointSquare and Families. The last
two are equivalent together to Endpoint. ReferenceSquare is a sufficient
test for JointSquare at a larger radius.
The marker assembly in the parent module avoids the raw JointSquare and FirstOrder tests.
It applies B21 before the square estimate, drops numerical errors from the
signed sum, and allows a different predictable policy for each hidden sample.
The alternative split of Families uses Excess and Tied. P16K2.T2 and P16K2.T3 are
explicit conditions on D0. The definitions of the constants precede all
instances. Sources are combination.md §§2–3, ties.md §§1–3 and words.md §5.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical
open altAgy.W2

set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option autoImplicit false

/-! ## Tube before inputs -/
section Prices
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ" => (D0.tolerance hd ε h)
local notation "r" => (D0.tube hd ε h)
local notation "rA" => (Exists.choose (D0.activity hd ε h))

/- We share P16K2.T2 and P16K2.T3 verbatim. The latter is
  D0.tube hd ε h ≤ P16K2.sigCap hd ε h ∧ D0.tube hd ε h ≤ P16K2.loadCap hd ε h.
No constant depends on an instance or a quadrature. -/
def sigRate : ℝ :=
  r * (8 * cPiB25 d * P16K2.sigPrice hd ε h) / min 1 (D0.base0 hd ε h * (τ).ρ)

def tieRate : ℝ := 2 * (altOpusPI.C_PI hd ε h * r) ^ 2 * P4R.schurM hd ε h

def squareRate : ℝ := (r / rA) ^ 2 * (1 + (τ).ξ30)

theorem b20_pos : 0 < SCCube.b20C (δK hd ε h) :=
  P16K2.b20C_pos _ (δK_pos hd ε h)

theorem factors_pos :
    0 < min 1 (D0.base0 hd ε h * (τ).ρ) ∧ 0 < 8 * cPiB25 d * P16K2.sigPrice hd ε h := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hs := P16K2.sigPrice_pos hd ε h
  have hp : 0 < cPiB25 d := by unfold cPiB25; positivity
  exact ⟨lt_min one_pos (mul_pos hB hρ), mul_pos (mul_pos (by norm_num) hp) hs⟩

/-- The Revision 8 cap in terms of D0 constants alone. -/
def capped : ℝ :=
  P16K2.D0Text8.tubeD08 hd ε h

theorem feasible :
    0 < capped hd ε h ∧
    capped hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε) ∧
    capped hd ε h ≤ P16K2.sigCap hd ε h ∧ capped hd ε h ≤ P16K2.loadCap hd ε h :=
  P16K2.D0Text8.T2T3_D08 hd ε h

theorem sig_paid (h3 : P16K2.T3 hd ε h) : sigRate hd ε h ≤ (τ).χ := by
  obtain ⟨hm, hf⟩ := factors_pos hd ε h
  exact (div_le_iff₀ hm).mpr ((le_div_iff₀ hf).mp h3.1)

theorem square_paid (h3 : P16K2.T3 hd ε h) :
    SCCube.b20C (δK hd ε h) * squareRate hd ε h ≤ (τ).χ / 8 := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have hχ := (D0.tolerance_pos hd ε h).1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hb := b20_pos hd ε h
  have hq := h3.2
  unfold P16K2.loadCap at hq
  rw [mul_comm] at hq
  have hs := pow_le_pow_left₀ (div_nonneg (D0.tube_pos hd ε h).le ha.le)
    ((div_le_iff₀ ha).mpr hq) 2
  rw [Real.sq_sqrt (by positivity)] at hs
  have hp := (le_div_iff₀ (by positivity)).mp hs
  unfold squareRate
  linarith only [hp]

theorem tie_paid {m : ℕ} (Q : Quadrature d m) (h2 : P16K2.T2 hd ε h) :
    tieRate hd ε h ≤ (τ).χ :=
  altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) h2 (C := altOpusPI.C_PI hd ε h)

end Prices

section Placement
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "I₀" => (Fin (List.length C₀))
local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (D0.base0 hd ε h)

def degree (i : I₀) := Copies.order (D8.uGrade ((C₀).get i))

/-- D4.split and D8.uGrade. The source of a nonempty placement cannot be neutral. -/
theorem degree_pos (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀)
    (hi : (C₀).get i ≠ []) : 0 < degree hd Q ε h p x w i :=
  P16K2.comp_degree_pos hd Q ε h p x w hx hw i hi

/-- In particular this includes every unmarked required component, even a wall. -/
theorem component_positive (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Γ₀) :
    0 < degree hd Q ε h p x w γ.1 :=
  degree_pos hd Q ε h p x w hx hw γ.1 γ.2.1

/-- Every occupied permanent and every allowed free site has a separate input degree. -/
theorem reserved_degree (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀)
    {J : Finset (Fin x.t)} (hJ : Copies.Allows x.P w (Copies.label hd Q ε h p x w i) J) :
    (Copies.signature hd Q ε h p x w i).val.card + J.card ≤ degree hd Q ε h p x w i := by
  have hh := Copies.marked_degree hd Q ε h p x w hx (x.P.sdl_bareLive_of_live w hw) i
  have hsub := card_le_card hJ.1
  unfold degree Copies.order
  omega

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

def sitePrice (i : Fin (D8.placements (plan hd Q ε h) p x w).length) : ℝ :=
  ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ *
    Real.exp (δ₀ * ((P16K2S.fpS hd Q ε h p x w i).card : ℝ))

/-- Exact deletion on the disjoint sum of sites (combination.md:97). -/
theorem deletion (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : I₀) :
    optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i)
        (univ \ fp hd Q ε h p x w i) =
      optional' hd Q ε h p x w η a u z v θ (univ \ P16K2S.fpS hd Q ε h p x w i) := by
  unfold P16K2S.fpS
  rw [optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw, optional'_eq_optGas_Zavoid,
    siteTime_sdiff_footprint', siteAvoid_sdiff_footprint', siteTime_univ, siteAvoid_univ,
    empty_union]
  rfl

/-- P1a at the full set suffices. No individual deletion cost is needed. -/
theorem class_bound_of_delete {B : ℝ}
    (hdZ : ∀ Y, ‖optional' hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp B * Real.exp (δ₀ * Y.card))
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.inner hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp B *
        ∑ i ∈ reqIdx hd Q ε h p x w D k, sitePrice hd Q ε h p x w η a u z v θ i := by
  have e := p1a_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k univ
  simp only [subset_univ, filter_true] at e
  rw [← Fibre.restrict_univ, e]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [deletion hd Q ε h p x w η a u z v θ hx hw, norm_mul, sitePrice, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (hdZ (P16K2S.fpS hd Q ε h p x w i)) (norm_nonneg _)

theorem class_bound (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ‖Copies.inner hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ₀) *
        ∑ i ∈ reqIdx hd Q ε h p x w D k, sitePrice hd Q ε h p x w η a u z v θ i :=
  class_bound_of_delete hd Q ε h p x w η a u z v θ
    (Connected.optional _ (optional'_empty hd Q ε h p x w η a u z v θ) (δK_pos hd ε h))
    hx ht hn hw hm hη D k

private theorem sum_decomposition {α β : Type} {s : Finset α} {T : Finset (Finset β)}
    (val : β → α) (raw : α → ℂ) (cardF tf df : α → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, cardF i = tf i + df i)
    (dec : α → Finset β) (hi : Set.InjOn dec ↑s)
    (hs : ∀ i ∈ s, dec i ∈ T ∧ ‖raw i‖ ≤ ∏ γ ∈ dec i, ‖raw (val γ)‖ ∧
      tf i ≤ ∑ γ ∈ dec i, tf (val γ) ∧ df i ≤ ∑ γ ∈ dec i, df (val γ)) :
    ∑ i ∈ s, ‖raw i‖ * Real.exp (δ * cardF i) ≤
    ∑ ρ ∈ T, ∏ γ ∈ ρ, ‖raw (val γ)‖ * Real.exp (δ * cardF (val γ)) := by
  refine le_trans ?_ (sum_le_of_injOn (f := fun ρ : Finset β => ∏ γ ∈ ρ, ‖raw (val γ)‖ *
    Real.exp (δ * cardF (val γ))) hi (fun i h' => (hs i h').1)
    (fun ρ _ => prod_nonneg fun γ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
  refine sum_le_sum fun i h' => ?_
  obtain ⟨-, hw', hf, hq⟩ := hs i h'
  have hh : cardF i ≤ ∑ γ ∈ dec i, cardF (val γ) := by
    simp only [hc, sum_add_distrib]
    exact Nat.add_le_add hf hq
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  refine mul_le_mul hw' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hδ))
    (Real.exp_pos _).le (prod_nonneg fun _ _ => norm_nonneg _)
  exact_mod_cast hh

/-- The original P1b suffices with the extended support price. -/
theorem components (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    ∑ i ∈ reqIdx hd Q ε h p x w D k, sitePrice hd Q ε h p x w η a u z v θ i ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, sitePrice hd Q ε h p x w η a u z v θ γ.1 := by
  obtain ⟨dec, hi, hs⟩ := p1b_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  unfold sitePrice
  exact sum_decomposition (s := reqIdx hd Q ε h p x w D k) (T := clsC hd Q ε h p x w D k)
    (fun γ : Γ₀ => γ.val) (Fibre.raw hd Q ε h p x w η a u z v θ)
    (fun i => (P16K2S.fpS hd Q ε h p x w i).card)
    (fun i => (fp hd Q ε h p x w i).card)
    (fun i => (dts hd Q ε h p x w i).card) (δK_pos hd ε h).le
    (fun i => P16K2S.card_footprint' hd Q ε h x ((C₀).get i)) dec hi hs

/-! ## M2. Positive prices only after summing the optional gas -/
local notation "N₀" => (Copies.names hd Q ε h p x w)
local notation "S₀" => (Witness.Sig (permBare x.P w))

def family (D : S₀) (J : Finset (Fin x.t)) : ℝ :=
  ∑ k ∈ N₀, if Copies.Allows x.P w k J then
    (∑ i ∈ reqIdx hd Q ε h p x w D k, sitePrice hd Q ε h p x w η a u z v θ i) /
      Witness.wt (permBare x.P w) B₀ (KBDTol.ρ τ₀) D else 0

theorem family_nonneg (D : S₀) (J : Finset (Fin x.t)) : 0 ≤ family hd Q ε h p x w η a u z v θ D J := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  unfold family
  refine sum_nonneg fun k _ => ?_
  split
  · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hp.le
  · exact le_rfl

theorem mass_le_of_delete {B : ℝ}
    (hdZ : ∀ Y, ‖optional' hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp B * Real.exp (δ₀ * Y.card))
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : S₀) (J : Finset (Fin x.t)) :
    Copies.mass x.P w N₀ (Copies.normalized hd Q ε h p x w η a u z v θ D) J ≤
      Real.exp B *
        family hd Q ε h p x w η a u z v θ D J := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [family, Finset.mul_sum, Copies.mass]
  refine sum_le_sum fun k _ => ?_
  unfold Copies.contribution
  split
  · rw [Copies.normalized, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (class_bound_of_delete hd Q ε h p x w η a u z v θ hdZ hx ht hn hw hm hη D k) hp.le
  · rw [mul_zero]

theorem mass_le (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : S₀) (J : Finset (Fin x.t)) :
    Copies.mass x.P w N₀ (Copies.normalized hd Q ε h p x w η a u z v θ D) J ≤
      Real.exp (Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ₀) *
        family hd Q ε h p x w η a u z v θ D J :=
  mass_le_of_delete hd Q ε h p x w η a u z v θ
    (Connected.optional _ (optional'_empty hd Q ε h p x w η a u z v θ) (δK_pos hd ε h))
    hx ht hn hw hm hη D J

theorem charge_le_of_delete {B : ℝ}
    (hdZ : ∀ Y, ‖optional' hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp B * Real.exp (δ₀ * Y.card))
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : S₀) :
    Copies.charge hd Q ε h p x w η a u z v θ D ≤
      Real.exp B ^ 2 *
        Copies.totalSq (family hd Q ε h p x w η a u z v θ D) univ := by
  refine (Copies.square_mass x.P w N₀ (Copies.normalized hd Q ε h p x w η a u z v θ D) Q hd).trans ?_
  rw [Copies.totalSq, Finset.mul_sum]
  refine sum_le_sum fun J _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun k _ =>
    Copies.c_nonneg x.P w (Copies.normalized hd Q ε h p x w η a u z v θ D) J k)
    (mass_le_of_delete hd Q ε h p x w η a u z v θ hdZ hx ht hn hw hm hη D J) 2

theorem charge_le (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (D : S₀) :
    Copies.charge hd Q ε h p x w η a u z v θ D ≤
      Real.exp (Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ₀) ^ 2 *
        Copies.totalSq (family hd Q ε h p x w η a u z v θ D) univ :=
  charge_le_of_delete hd Q ε h p x w η a u z v θ
    (Connected.optional _ (optional'_empty hd Q ε h p x w η a u z v θ) (δK_pos hd ε h))
    hx ht hn hw hm hη D

end Placement

/-! ## Optional square loads on the two kinds of site -/
section Optional
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "A₀" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)

def signedSum : ℝ := (∑ γ : A₀, optW hd Q ε h p x w η a u z v θ γ).re

def optPrice (γ : A₀) : ℝ :=
  ‖optW hd Q ε h p x w η a u z v θ γ‖ * Real.exp (δ₀ * ((altAgy.footprint' L₀ x γ.1.1.2).card : ℝ))

def timeSq : ℝ :=
  ∑ i : Fin (x.t + 1),
    (∑ γ ∈ (univ : Finset A₀).filter (fun γ => i ∈ optF hd Q ε h p x w γ), optPrice hd Q ε h p x w η a u z v θ γ) ^ 2

def dartSq : ℝ :=
  ∑ q : D8.Dart x,
    (∑ γ ∈ (univ : Finset A₀).filter (fun γ => q ∈ optQ hd Q ε h p x w γ), optPrice hd Q ε h p x w η a u z v θ γ) ^ 2

theorem b20 :
    Connected.exponent (optional' hd Q ε h p x w η a u z v θ) δ₀ ≤ signedSum hd Q ε h p x w η a u z v θ +
      SCCube.b20C δ₀ * (timeSq hd Q ε h p x w η a u z v θ +
        dartSq hd Q ε h p x w η a u z v θ) :=
  connected_exponent_optional'_le hd Q ε h p x w η a u z v θ (δK_pos hd ε h)

end Optional

/-! ## Analytic statements

The optional first moment is signed. The potential sees the covered view and
the entire slot history. In particular it can account for an issue at its
last issuing time. A time-independent choice per reader is unnecessary.
-/

def FirstOrder : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    signedSum hd Q ε h p x w η a u z v θ +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8

/-- B20 at the actual input. Both kinds of sites share the same reserve. -/
def JointSquare : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    timeSq hd Q ε h p x w η a u z v θ + dartSq hd Q ε h p x w η a u z v θ ≤
      squareRate hd ε h * scoreE hd Q ε h p x w η a

/-- The exterior price includes the permanent signature normalizer.
The two copies share a free priority set J, but their placements may differ. -/
def Families : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∀ D : Witness.Sig (permBare x.P w),
      Copies.totalSq (family hd Q ε h p x w η a u z v θ D) univ ≤
        Real.exp ((sigRate hd ε h / 2 + tieRate hd ε h) * scoreE hd Q ε h p x w η a)

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

/-- B20 and the guarded Doob hedge leave one quarter of χ for this exponent. -/
theorem optional_paid (h3 : FirstOrder) (hS : JointSquare) (hT2 : P16K2.T2 hd ε h) (hT3 : P16K2.T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hex : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0)
    {u : U3} (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv) :
    ∃ r : Input hd Q ε h p x,
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
      Connected.exponent (optional' hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 := by
  obtain ⟨G, hb, hl⟩ := h3 hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  let r : Input hd Q ε h p x := fun q a _ _ _ => hedge (P16K.P3.condPot x.t (G q a))
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  have hb' : ∀ b, Good x b →
      variation (r (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b :=
    fun b hgb => (changes_bound _ hd b).trans (hb η hη a b hgb)
  have hlin := P16K.P3.linear_play_eq hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
    (Score.view hd Q ε h p x η) a u z v hb' w hg
  have he : G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) =
      linear (r (Score.view hd Q ε h p x η) a u z v) w +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] :=
    P16K.P3.linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
  have h1 := hl w hw hm η hη a θ
  have hs := hS hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hp := mul_le_mul_of_nonneg_right (square_paid hd ε h hT3)
    (P4R.scoreE_nonneg hd Q ε h p x w η a)
  have hc := mul_le_mul_of_nonneg_left hs (b20_pos hd ε h).le
  rw [← mul_assoc] at hc
  rw [hlin]
  refine (b20 hd Q ε h p x w η a u z v θ).trans ?_
  linarith only [hc.trans hp, he, h1]

private theorem combine {b c χ e l σ t : ℝ} (he : 0 ≤ e) (hs : σ ≤ χ) (ht : t ≤ χ)
    (hb : b ≤ l + χ * e / 4) (hc : c ≤ Real.exp ((σ / 2 + t) * e)) :
    Real.exp b ^ 2 * c ≤ 2 * Real.exp (2 * l + 2 * χ * e) := by
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1 : ℝ) ≤ 2))
  linarith only [hb, mul_le_mul_of_nonneg_right hs he, mul_le_mul_of_nonneg_right ht he]

end Assembly

/-- Conditional assembly to precisely P16.KbdGoal. -/
theorem kbdGoal_of_v2_cx
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T3 hd ε h)
    (hF : FirstOrder) (hS : JointSquare) (hM : Families) : P16.KbdGoal := by
  intro d m hd Q ε h p x hx
  change KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
    (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB x.n x.T
  have h2 := hT2 hd ε h
  have h3 := hT3 hd ε h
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
    obtain ⟨r, hr⟩ := optional_paid hd Q ε h p x hF hS h2 h3 hx
      (lt_of_not_ge ht) (lt_of_not_ge hn) hm hu' hu hz' hz hv
    have ht1 : 1 ≤ x.t := by omega
    let f := altAgy.euStatic hd Q ε h p x
    have hf := altAgy.euStatic_nonneg hd Q ε h p x
    have hp := altAgy.euStatic_paid hd Q ε h p x ht1
    apply altAgyR2.square_of_live_charge_indep hd Q ε h p x hx
      (data hd Q ε h p x f r hf hp) hu hz hv
    intro w η a hw hmask
    refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hmask⟩ η a,
      fun hl hη θ D => ?_⟩
    have hM' := hM hd Q ε h p x h2 h3 hx (lt_of_not_ge ht) (lt_of_not_ge hn)
      u hu' hu z hz' hz v hv w hl hmask η hη a θ D
    exact (charge_le hd Q ε h p x w η a u z v θ hx (lt_of_not_ge ht) (lt_of_not_ge hn)
      hl hmask hη D).trans (combine (P4R.scoreE_nonneg hd Q ε h p x w η a)
        (sig_paid hd ε h h3) (tie_paid hd ε h Q h2) (hr w hl hmask η hη a θ) hM')
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

/-! ## Removing the variable tube input from the optional square estimates -/

section Scale
attribute [local irreducible] D0.tube D0.variation D0.envelope
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "act₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)
local notation "λ₀" => (r₀ / act₀)
local notation "A₀" => (OptComp hd Q ε h p x w)
variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

def radial : U3 := fun _ => Complex.ofReal act₀

local notation "uA" => (radial hd ε h)

theorem ratio_range : 0 < λ₀ ∧ λ₀ ≤ 1 := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have hb : 1 ≤ Copies.divisor hd ε h := by
    have he := D0.envelope_pos hd ε h
    unfold Copies.divisor
    have hc : 0 ≤ (D0.auxPrice d (D0.small hd ε) : ℝ) := by positivity
    linarith only [he, hc]
  exact ⟨div_pos (D0.tube_pos hd ε h) ha, (div_le_one ha).mpr
    ((altOpusPI.tube_le_act_now hd ε h).trans (div_le_self ha.le hb))⟩

/-- Even on a single wall, lack of a mark does not forfeit the activity gain. -/
theorem mon_scale (hu : ∀ j, ‖u j‖ ≤ r₀) (k : A3) (hk : 0 < Copies.order k) :
    ‖mon k u‖ ≤ λ₀ * ‖mon k uA‖ := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have hr := D0.tube_pos hd ε h
  have h1 : ‖mon k u‖ ≤ r₀ ^ Copies.order k := by
    unfold mon Copies.order
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    gcongr <;> exact hu _
  have h2 : ‖mon k uA‖ = act₀ ^ Copies.order k := by
    simp only [mon, radial, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, Copies.order, pow_add]
  have hb := ratio_range hd ε h
  rw [h2]
  refine h1.trans ?_
  calc
    _ = (λ₀ * act₀) ^ Copies.order k := by rw [div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hb.1.le hb.2 hk.ne') (by positivity)

theorem optional_scale (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ r₀) (γ : A₀) :
    optPrice hd Q ε h p x w η a u z v θ γ ≤ λ₀ * optPrice hd Q ε h p x w η a uA z v θ γ := by
  let i := (P1.ePl hd Q ε h p x w hx).symm γ.1
  have hi : (D8.placements L₀ p x w).get i = γ.1.1.2 :=
    P1.get_ePl_symm hd Q ε h p x w hx γ.1
  have hn := degree_pos hd Q ε h p x w hx hw i (by rw [hi]; exact γ.2.2.1)
  unfold degree at hn
  rw [hi] at hn
  have hm := mon_scale hd ε h u hu _ hn
  unfold optPrice optW altAgy.rawExact
  simp only [norm_mul, mul_assoc]
  rw [← mul_assoc λ₀]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

private theorem scale_squares {ι α : Type} [Fintype ι] {f g : α → ℝ} {c : ℝ}
    (s : ι → Finset α) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, f i ≤ c * g i) :
    (∑ j, (∑ i ∈ s j, f i) ^ 2) ≤ c ^ 2 * ∑ j, (∑ i ∈ s j, g i) ^ 2 := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow, Finset.mul_sum]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hf i) (sum_le_sum fun i _ => hg i) 2

theorem joint_scale (hx : OK (L₀).K ε p x) (hw : x.P.live w) (hu : ∀ j, ‖u j‖ ≤ r₀) :
    timeSq hd Q ε h p x w η a u z v θ + dartSq hd Q ε h p x w η a u z v θ ≤
    λ₀ ^ 2 * (timeSq hd Q ε h p x w η a uA z v θ + dartSq hd Q ε h p x w η a uA z v θ) := by
  have hf (γ : A₀) : 0 ≤ optPrice hd Q ε h p x w η a u z v θ γ :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hg := optional_scale hd Q ε h p x w η a u z v θ hx hw hu
  rw [mul_add]
  exact add_le_add (scale_squares (fun i : Fin (x.t + 1) =>
    univ.filter (fun γ : A₀ => i ∈ optF hd Q ε h p x w γ)) hf hg)
    (scale_squares (fun q : D8.Dart x =>
    univ.filter (fun γ : A₀ => q ∈ optQ hd Q ε h p x w γ)) hf hg)

end Scale

/-- The two reference loads share a reserve. In particular an unusually
large individual dart need not have load at most one. -/
def ReferenceSquare : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    timeSq hd Q ε h p x w η a (radial hd ε h) z v θ +
      dartSq hd Q ε h p x w η a (radial hd ε h) z v θ ≤
      (1 + (D0.tolerance hd ε h).ξ30) * scoreE hd Q ε h p x w η a

theorem jointSquare_of_reference (hs : ReferenceSquare) : JointSquare := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u _ hu z hz hz' v hv w hw hm η hη a θ
  have hh := hs hd Q ε h p x h2 h3 hx ht hn z hz hz' v hv w hw hm η hη a θ
  rw [squareRate, mul_assoc]
  exact (joint_scale hd Q ε h p x w η a u z v θ hx hw hu).trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

/-! ## A sufficient one-copy test for Families

The pieces paired with an identical free priority set are represented by a
partition of that set into nonempty blocks. The coefficient K A is the
total price assigned to a block A. Costs with no free marks belong entirely
to the exterior exponential. This does not require a linear bound on the
number or total weight of all link-connected unmarked components.
-/

section Blocks
open altNamed.Polymer
variable {t : ℕ}

/-- The coefficient of J in the disjoint-set product of the block prices. -/
def blocks (K : Finset (Fin t) → ℝ) : Finset (Fin t) → ℝ :=
  cost id K (fun _ _ => true)

def incident (K : Finset (Fin t) → ℝ) (j : Fin t) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset (Fin t) => j ∈ A), K A

/-- M2 with the exterior price paid once per copy. -/
def Excess (f K : Finset (Fin t) → ℝ) (s : ℝ) : Prop :=
  ∀ J, f J ≤ Real.exp (s / 4) * blocks K J

def Tied (K : Finset (Fin t) → ℝ) (r : ℝ) : Prop :=
  ∑ j, incident K j ^ 2 ≤ r

theorem blocks_bound {K : Finset (Fin t) → ℝ} (hK : ∀ A, 0 ≤ K A) (h0 : K ∅ = 0)
    {r : ℝ} (ht : Tied K r) : Copies.totalSq (blocks K) univ ≤ Real.exp r := by
  have hp : Copies.Peel (blocks K) (charge id K) := cost_peel hK
  have hn : ∀ J, 0 ≤ blocks K J := cost_nonneg hK
  have he : blocks K ∅ ≤ 1 := by
    have h₁ : blocks K ∅ ≤
        Real.exp (∑ A ∈ univ.filter (fun A : Finset (Fin t) => id A = ∅), K A) :=
      cost_empty_le hK
    have hz : (∑ A ∈ univ.filter (fun A : Finset (Fin t) => id A = ∅), K A) = 0 :=
      sum_eq_zero fun A hA => (congrArg K (show A = ∅ from (mem_filter.mp hA).2)).trans h0
    rw [hz, Real.exp_zero] at h₁
    exact h₁
  have hs : ∑ j, Copies.weight (charge id K) j ^ 2 ≤ r := by
    simp_rw [charge_weight]
    exact ht
  refine (Copies.total_bound _ _ hn (fun j A => charge_nonneg hK j A) hp univ).trans ?_
  refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans (Real.exp_le_exp.mpr hs)
  exact pow_le_one₀ (hn _) he

theorem families_of_blocks {f K : Finset (Fin t) → ℝ} {σ r e : ℝ} (hf : ∀ J, 0 ≤ f J)
    (hK : ∀ A, 0 ≤ K A) (h0 : K ∅ = 0) (hu : Excess f K (σ * e))
    (ht : Tied K (r * e)) :
    Copies.totalSq f univ ≤ Real.exp ((σ / 2 + r) * e) := by
  have h1 : Copies.totalSq f univ ≤
      Real.exp (σ * e / 4) ^ 2 * Copies.totalSq (blocks K) univ := by
    unfold Copies.totalSq
    rw [Finset.mul_sum]
    refine sum_le_sum fun J _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hf J) (hu J) 2
  refine h1.trans ((mul_le_mul_of_nonneg_left (blocks_bound hK h0 ht)
    (sq_nonneg _)).trans_eq ?_)
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Blocks

section Marked
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (altOpusPI.C_PI hd ε h)
variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- One way of proving Tied by the existing squared R2 kernel argument. -/
def Kernel (K : Finset (Fin x.t) → ℝ) : Prop :=
  ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
    (∀ j, incident K j ≤
      (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
        C₀ * (L₀).K.ρu * b j) ∧
    ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ altAgyR2.G_R2 hd ε * (k + 1) + l then
      C₀ * (L₀).K.ρu *
        ((L₀).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
          altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0

theorem tied_of_kernel (ht : (L₀).block.g < x.t) (hw : x.P.live w)
    {K : Finset (Fin x.t) → ℝ} (hK : ∀ A, 0 ≤ K A)
    (hk : Kernel hd Q ε h p x w η a K) :
    Tied K (tieRate hd ε h * scoreE hd Q ε h p x w η a) := by
  obtain ⟨b, hb, ch, hm, hc⟩ := hk
  exact P4R.sq_le_of_kernel hd Q ε h p x (altOpusPI.C_PI_pos hd ε h).le ht hw η a hb ch
    (incident K) (fun _ => sum_nonneg fun A _ => hK A) hm hc

/-- The P1b alternative for local exterior estimates. Replacing family by
this larger cost in Excess is sufficient. It may forget compatibility,
so the main assembly leaves this step optional. -/
def componentFamily (D : Witness.Sig (permBare x.P w)) (J : Finset (Fin x.t)) : ℝ :=
  ∑ k ∈ Copies.names hd Q ε h p x w, if Copies.Allows x.P w k J then
    (∑ ρ ∈ clsC hd Q ε h p x w D k,
      ∏ γ ∈ ρ, sitePrice hd Q ε h p x w η a u z v θ γ.1) /
        Witness.wt (permBare x.P w) (D0.base0 hd ε h) (D0.tolerance hd ε h).ρ D else 0

theorem excess_of_components (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (D : Witness.Sig (permBare x.P w))
    {K : Finset (Fin x.t) → ℝ} {s : ℝ}
    (he : Excess (componentFamily hd Q ε h p x w η a u z v θ D) K s) :
    Excess (family hd Q ε h p x w η a u z v θ D) K s := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  intro J
  refine le_trans ?_ (he J)
  unfold componentFamily family
  refine sum_le_sum fun k _ => ?_
  split
  · exact div_le_div_of_nonneg_right
      (components hd Q ε h p x w η a u z v θ hx ht hn hw hm hη D k) hp.le
  · exact le_rfl

end Marked

/-- Use one set of block prices both to sum the exterior placements
and to bound the tied square. -/
def BlockPrices : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∀ D : Witness.Sig (permBare x.P w),
      ∃ K : Finset (Fin x.t) → ℝ, (∀ A, 0 ≤ K A) ∧ K ∅ = 0 ∧
        Excess (family hd Q ε h p x w η a u z v θ D) K
          (sigRate hd ε h * scoreE hd Q ε h p x w η a) ∧
        Tied K (tieRate hd ε h * scoreE hd Q ε h p x w η a)

theorem families_of_prices (hP : BlockPrices) : Families := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ D
  obtain ⟨K, hK, h0, he, ht'⟩ :=
    hP hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ D
  exact families_of_blocks (family_nonneg hd Q ε h p x w η a u z v θ D) hK h0 he ht'

theorem kbdGoal_of_blocks
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T3 hd ε h)
    (hF : FirstOrder) (hS : ReferenceSquare) (hP : BlockPrices) : P16.KbdGoal :=
  kbdGoal_of_v2_cx hT2 hT3 hF (jointSquare_of_reference hS) (families_of_prices hP)

/-! ## A single real endpoint for both unsigned estimates

Unlike the reference-activity estimate, this is an equivalence. The signed
first moment remains at the requested complex input. The other two tests
can use the same pair of positive real radii, leaving v and θ unchanged.
-/

section Endpoint
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

def upperU : U3 := fun _ => Complex.ofReal (D0.tube hd ε h)
def upperZ : ℂ := Complex.ofReal (Real.exp (D0.tube hd ε h))

theorem upperU_norm (j) : ‖upperU hd ε h j‖ = D0.tube hd ε h := by
  simp only [upperU, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]

theorem upperZ_norm : ‖upperZ hd ε h‖ = Real.exp (D0.tube hd ε h) := by
  simp only [upperZ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem upperU_ne : upperU hd ε h ≠ 0 := by
  intro he
  have hn := upperU_norm hd ε h 0
  rw [he, Pi.zero_apply, norm_zero] at hn
  exact (D0.tube_pos hd ε h).ne hn

theorem upperZ_ne : upperZ hd ε h ≠ 0 := by
  intro he
  have hn := upperZ_norm hd ε h
  rw [he, norm_zero] at hn
  exact (Real.exp_pos _).ne hn

end Endpoint

section Reductions
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "uE" => (upperU hd ε h)
local notation "zE" => (upperZ hd ε h)
local notation "Ω₀" => (OptComp hd Q ε h p x w)

private theorem raw_endpoint (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (c : List (Part d x.t)) :
    ‖altAgy.rawExact hd Q ε h p x w η a u z v θ c‖ ≤
      ‖altAgy.rawExact hd Q ε h p x w η a uE zE v θ c‖ := by
  have hu' (j) : ‖u j‖ ≤ ‖uE j‖ := (hu j).trans_eq (upperU_norm hd ε h j).symm
  have hz' : ‖z‖ ≤ ‖zE‖ := hz.trans_eq (upperZ_norm hd ε h).symm
  have hm : ‖mon (D8.uGrade c) u‖ ≤ ‖mon (D8.uGrade c) uE‖ := by
    simp only [mon, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu' _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hu' _) _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (hu' _) _) (by positivity) (by positivity)
  simp only [altAgy.rawExact, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (norm_nonneg _)
  exact mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (norm_nonneg _)

theorem joint_endpoint (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    timeSq hd Q ε h p x w η a u z v θ + dartSq hd Q ε h p x w η a u z v θ ≤
    timeSq hd Q ε h p x w η a uE zE v θ + dartSq hd Q ε h p x w η a uE zE v θ := by
  have f (γ : Ω₀) : 0 ≤ optPrice hd Q ε h p x w η a u z v θ γ :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have g (γ : Ω₀) : optPrice hd Q ε h p x w η a u z v θ γ ≤
      optPrice hd Q ε h p x w η a uE zE v θ γ :=
    mul_le_mul_of_nonneg_right (raw_endpoint hd Q ε h p x w η a u z v θ hu hz γ.1.1.2)
      (Real.exp_pos _).le
  unfold timeSq dartSq
  apply add_le_add
  · exact sum_le_sum fun _ _ => pow_le_pow_left₀ (sum_nonneg fun γ _ => f γ)
      (sum_le_sum fun γ _ => g γ) 2
  · exact sum_le_sum fun _ _ => pow_le_pow_left₀ (sum_nonneg fun γ _ => f γ)
      (sum_le_sum fun γ _ => g γ) 2

theorem family_endpoint (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (D : Witness.Sig (permBare x.P w)) (J : Finset (Fin x.t)) :
    family hd Q ε h p x w η a u z v θ D J ≤ family hd Q ε h p x w η a uE zE v θ D J := by
  have hp := Witness.price (permBare x.P w) (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  unfold family
  refine sum_le_sum fun k _ => ?_
  split
  · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hp.le
    unfold sitePrice
    rw [altAgy.raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw i,
        altAgy.raw_eq_rawExact hd Q ε h p x w η a uE zE v θ hx hw i]
    exact mul_le_mul_of_nonneg_right (raw_endpoint hd Q ε h p x w η a u z v θ hu hz _)
      (Real.exp_pos _).le
  · exact le_rfl

end Reductions

/-- The entire unsigned obligation evaluated at one real pair. -/
def Endpoint : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  P16K2.T2 hd ε h → P16K2.T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    timeSq hd Q ε h p x w η a (upperU hd ε h) (upperZ hd ε h) v θ +
      dartSq hd Q ε h p x w η a (upperU hd ε h) (upperZ hd ε h) v θ ≤
        squareRate hd ε h * scoreE hd Q ε h p x w η a ∧
    ∀ D : Witness.Sig (permBare x.P w),
      Copies.totalSq (family hd Q ε h p x w η a (upperU hd ε h) (upperZ hd ε h) v θ D) univ ≤
        Real.exp ((sigRate hd ε h / 2 + tieRate hd ε h) * scoreE hd Q ε h p x w η a)

theorem endpoint_iff : Endpoint ↔ JointSquare ∧ Families := by
  constructor
  · intro he
    constructor
    · intro d m hd Q ε h p x h2 h3 hx ht hn u _ hu z _ hz v hv w hw hm η hη a θ
      exact (joint_endpoint hd Q ε h p x w η a u z v θ hu hz).trans
        (he hd Q ε h p x h2 h3 hx ht hn v hv w hw hm η hη a θ).1
    · intro d m hd Q ε h p x h2 h3 hx ht hn u _ hu z _ hz v hv w hw hm η hη a θ D
      refine le_trans ?_ ((he hd Q ε h p x h2 h3 hx ht hn v hv w hw hm η hη a θ).2 D)
      unfold Copies.totalSq
      exact sum_le_sum fun J _ => pow_le_pow_left₀ (family_nonneg hd Q ε h p x w η a u z v θ D J)
        (family_endpoint hd Q ε h p x w η a u z v θ hx hw hu hz D J) 2
  · rintro ⟨hs, hf⟩ d m hd Q ε h p x h2 h3 hx ht hn v hv w hw hm η hη a θ
    have hu (j) : ‖upperU hd ε h j‖ ≤ (plan hd Q ε h).K.ρu := (upperU_norm hd ε h j).le
    have hz : ‖upperZ hd ε h‖ ≤ Real.exp (plan hd Q ε h).K.ν := (upperZ_norm hd ε h).le
    exact ⟨hs hd Q ε h p x h2 h3 hx ht hn _ (upperU_ne hd ε h) hu _ (upperZ_ne hd ε h) hz
      v hv w hw hm η hη a θ,
      hf hd Q ε h p x h2 h3 hx ht hn _ (upperU_ne hd ε h) hu _ (upperZ_ne hd ε h) hz
        v hv w hw hm η hη a θ⟩

theorem kbdGoal_of_endpoint
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T3 hd ε h)
    (hF : FirstOrder) (hE : Endpoint) : P16.KbdGoal :=
  kbdGoal_of_v2_cx hT2 hT3 hF (endpoint_iff.mp hE).1 (endpoint_iff.mp hE).2

end CritFPTAS.CA1V2J.P16.P16K.V2CX
