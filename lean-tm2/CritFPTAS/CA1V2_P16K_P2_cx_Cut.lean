import CritFPTAS.CA1V2_P16K_P2_cx_Critical
import CritFPTAS.CA1V2_P16K_P2_cx

/-!
# A test for the pointwise dart price using a single stopped link

The witness is one occurrence in a real optional placement. The cost,
the first level, the cap and the two slots are those of that placement.
The cofactor removes its stopped link before evaluating the remaining
product. Its lower bound therefore involves no estimate of the link.

The remaining existence hypothesis is `CoherentLinks ε h c` for some
positive ε and c. It requires actual placements with arbitrarily deep
crossings, a uniformly nonzero cofactor, and no cancellation in the
direction of the chosen weight among terms using both selected darts.
No existence of such a family is claimed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx.Binary
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.W2 Classical
set_option maxHeartbeats 120000
set_option autoImplicit false
set_option maxRecDepth 3000
open private CritFPTAS.CA1V2J.P25.altAgy.RowsBefore.layT_truncCut_eq_cap from CritFPTAS.CA1V2_P25_alt_agy_RowsBefore

section Slot
open SC.Proj Probe2Layout
variable (L₀ : Plan 2) (hmin : la L₀.block.Lblk (lamK L₀.block.omegaK4 (L₀.block.g + 1) L₀.block.Bbuf) = 0)
include hmin
variable (p : Par) (x : Instc 2) (w : Word 2 x.t) (η : Ω L₀ p x)
  (I : IRec2 2) (r : RowD) (i : D6.Index 2 x.t)
local notation "T₀" => (CompT11.layT (n := 1) (D6.cut x w i (D6.physical x w i)))
local notation "draw₀" => (D6.observed x L₀ p (Prod.fst η))
local notation "rp₀" => (D6.actual x w L₀ (D6.Draw.status draw₀))
local notation "ρ₀" => (D6.cap x w L₀ rp₀ i)

lemma atDepth_eq (hch : r.ch = .stop) (hgap : D5.stopGap I.base r.pos = (L₀.block.g + 1))
    (hσ : (draw₀).spin = ∅) (hp : ∀ e, D8.status L₀ p x w η i e = false)
    {j : ℕ} (hj : j ≤ (T₀).mn) :
    D8.atDepth L₀ p x w η I r i j none = (root j : ℂ) := by
  let D := D8.slot x w i j
  let K := D6.Grid L₀ p x
  have ht : D8.T0D D = (PTree.full j : PTree 1) := by
    change CompT11.layT (n := 1) (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) j) = _
    rw [CritFPTAS.CA1V2J.P25.altAgy.RowsBefore.layT_truncCut_eq_cap, full_of_mn hj]
  have hs : D8.sigTD D ∅ = fun _ => false := by
    funext y
    unfold D8.sigTD pullS
    split <;> simp
  have hm (pins : D8.Mask 2) :
      D8.marks x D pins (D8.status L₀ p x w η i) = fun _ => false := by
    funext y
    simp [D8.marks, hp]
  dsimp only [D] at hm hs ht
  simp only [D8.atDepth, hch, hgap, hσ, D8.link, hm, hs, ht, notMem_empty, decide_false]
  exact vacant_z4U K.Lblk K.bblk K.Bbuf K.omegaK4 _ D.J j hmin

/-- The cost is at least j+1. Either ordering of the two cutoffs works. -/
theorem before_lower (j : ℕ) (hch : r.ch = .stop) (hterm : r.term = .u4E (L₀.block.g + 1) j)
    (hgap : D5.stopGap I.base r.pos = (L₀.block.g + 1))
    (hσ : (draw₀).spin = ∅) (hp : ∀ e, D8.status L₀ p x w η i e = false)
    (ht : j+1 ≤ (T₀).mn) (hj : j < ((rp₀).F.R i))
    (hcut : (ρ₀ ≤ j ∧ j < (D8.first L₀ p x w η i (L₀.block.g + 1) ((rp₀).F.R i) (L₀.block.g + 1))) ∨
      ((D8.first L₀ p x w η i (L₀.block.g + 1) ((rp₀).F.R i) (L₀.block.g + 1)) ≤ j ∧ j < ρ₀)) :
    j + 1 ≤ r.kappa ∧
    1 ≤ ((j:ℝ)+1) * (2 * ‖D8.before L₀ p x w η I r i‖) := by
  constructor
  · simp only [RowD.kappa, hterm]
    omega
  have hA0 := atDepth_eq L₀ hmin p x w η I r i hch hgap hσ hp ((Nat.le_succ j).trans ht)
  have hA1 := atDepth_eq L₀ hmin p x w η I r i hch hgap hσ hp ht
  have he : ‖(root j : ℂ) - (root (j+1) : ℂ)‖ = |root j - root (j+1)| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold D8.before
  dsimp only
  simp only [hch, hterm, hgap, SC.KID.RowSplitKind.termVal,
    hA0, hA1]
  rw [if_pos ⟨trivial, hj⟩]
  rcases hcut with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [if_pos h₁, if_neg (not_le.mpr h₂), sub_zero, he]
    exact change_lower j
  · rw [if_neg (not_le.mpr h₂), if_pos h₁, zero_sub, norm_neg, he]
    exact change_lower j

end Slot

section Row
open SC.Proj Probe2Layout
variable (L₀ : Plan 2) (p : Par) (x : Instc 2) (w : Word 2 x.t) (η : D6.Sample L₀ p x)
local notation "y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "draw₀" => (D6.observed x L₀ p η)
local notation "rp₀" => (D6.actual x w L₀ (D6.Draw.status draw₀))

/-- Only geometric and cutoff conditions on the selected row. -/
def Crosses (e : P7.Entry 2) (i : D6.Index 2 x.t) (j : ℕ) : Prop :=
  let R := (rp₀).F.R i
  let ρ := D6.cap x w L₀ rp₀ i
  let ℓ := D8.first L₀ p x w y₀ i (L₀.block.g + 1) R (L₀.block.g + 1)
  e.2.1.ch = .stop ∧ e.2.1.term = .u4E (L₀.block.g + 1) j ∧ D5.stopGap e.1.base e.2.1.pos = (L₀.block.g + 1) ∧
    D6.index x e.1 e.2 = some i ∧ (draw₀).spin = ∅ ∧
    (∀ z, D8.status L₀ p x w y₀ i z = false) ∧
    j + 1 ≤ (CompT11.layT (n := 1) (D6.cut x w i (D6.physical x w i))).mn ∧
    j < R ∧ ((ρ ≤ j ∧ j < ℓ) ∨ (ℓ ≤ j ∧ j < ρ))

lemma crossed_row (e : P7.Entry 2) (i : D6.Index 2 x.t) (j : ℕ)
    (hmin : la L₀.block.Lblk (lamK L₀.block.omegaK4 (L₀.block.g + 1) L₀.block.Bbuf) = 0)
    (hrow : Crosses L₀ p x w η e i j) :
    j + 1 ≤ e.2.1.kappa ∧
    1 ≤ ((j:ℝ)+1) * (2 * ‖D8.before L₀ p x w y₀ e.1 e.2.1 i‖) ∧
    altAgy.unitFixedRow L₀ p x w (le_refl 2) η e =
      D8.multiplier x w e.2 * D8.before L₀ p x w y₀ e.1 e.2.1 i := by
  obtain ⟨hch, htm, hgap, hi, hσ, hp, ht, hj, hcut⟩ := hrow
  have hb := before_lower L₀ hmin p x w y₀ e.1 e.2.1 i j hch htm hgap hσ hp ht hj hcut
  refine ⟨hb.1, hb.2, ?_⟩
  rw [altAgy.before_initial, altAgy.matScale, altAgy.unitFixedRow]
  simp only [hi, hch, htm, reduceCtorEq, ↓reduceIte, one_mul]

end Row

abbrev Test (d : ℕ) :=
  ∀ (L : Plan d) (p : Par) (x : Instc d), Word d x.t → D6.Sample L p x →
    P7.Entry d → D6.Index d x.t → ℕ → Prop

def Strong {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample L p x) (e : P7.Entry d) (i : D6.Index d x.t) (j : ℕ) : Prop :=
  let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  j + 1 ≤ e.2.1.kappa ∧
  1 ≤ ((j:ℝ)+1) * (2 * ‖D8.before L p x w y e.1 e.2.1 i‖) ∧
  altAgy.unitFixedRow L p x w hd η e =
    D8.multiplier x w e.2 * D8.before L p x w y e.1 e.2.1 i

def Checks {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (T : Test d) : Prop :=
  ∀ (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample L p x) (e : P7.Entry d)
    (i : D6.Index d x.t) (j : ℕ), T L p x w η e i j → Strong hd L p x w η e i j

open SC.Proj Probe2Layout in
lemma checks_crosses (L : Plan 2)
    (hmin : la L.block.Lblk (lamK L.block.omegaK4 (L.block.g + 1) L.block.Bbuf) = 0) :
    Checks (le_refl 2) L Crosses := by
  intro p x w η e i j
  exact crossed_row L p x w η e i j hmin

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "wt" => (optW hd Q ε h p x w η a 1 1 0 θ)

lemma kappa_le (γ : Γ) (l : P7.Occ x γ.1.1.2) :
    ((P7.ordered x γ.1.1.2).get l).2.1.kappa ≤ D8.zGrade γ.1.1.2 := by
  have hc := ((P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2).2.resolve_left γ.2.2.1
  obtain ⟨_, _, _, _, _, he⟩ := P7K.S1.mem_decorate.mp hc.1
  obtain ⟨I, hi, hm⟩ := List.mem_flatMap.mp (List.get_mem (P7.ordered x γ.1.1.2) l)
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
  rw [← heq]
  have hc' : I.cost ≤ D8.zGrade γ.1.1.2 := List.le_sum_of_mem (List.mem_map_of_mem hi)
  have hk : q.1.kappa ≤ (I.recd.base.rows.map RowD.kappa).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.of_mem_zip hq).1)
  have hcost : I.cost = I.recd.base.cost (L₀).block.toV1 := by
    rw [he] at hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rfl
  apply le_trans hk
  rw [hcost, IRec.cost] at hc'
  exact le_trans (Nat.le_add_left _ _) hc'

def cofactor (γ : Γ) (l : P7.Occ x γ.1.1.2) : ℂ :=
  let c := γ.1.1.2
  let e := (P7.ordered x c).get l
  Readers.outer L₀ p x w c η a *
    (if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0) *
    D8.multiplier x w e.2 *
    (∏ k ∈ univ.erase l, altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get k)) *
    Copies.scalar Q L₀ p x.P w θ c

lemma link_cost (γ : Γ) (l : P7.Occ x γ.1.1.2) (i : D6.Index d x.t) (j : ℕ)
    (hrow : Strong hd L₀ p x w η ((P7.ordered x γ.1.1.2).get l) i j) :
    j + 1 ≤ D8.zGrade γ.1.1.2 ∧
      ‖cofactor hd Q ε h p x w η a θ γ l‖ ≤
        2 * (D8.zGrade γ.1.1.2 : ℝ) * ‖wt γ‖ := by
  let e := (P7.ordered x γ.1.1.2).get l
  change Strong hd L₀ p x w η e i j at hrow
  unfold Strong at hrow
  obtain ⟨hk, hb, hfix⟩ := hrow
  have hz := hk.trans (kappa_le hd Q ε h p x w γ l)
  refine ⟨hz, ?_⟩
  have he : wt γ = cofactor hd Q ε h p x w η a θ γ l *
      D8.before L₀ p x w y₀ e.1 e.2.1 i := by
    rw [optW, altAgy.rawExact, opt_product hd Q ε h p x w η γ 0,
      altAgy.unitFixedProduct, ← mul_prod_erase _ _ (mem_univ l)]
    unfold e at hfix
    rw [hfix]
    simp only [cofactor, mon, Pi.one_apply, one_pow, one_mul]
    ring
  rw [he, norm_mul]
  have hjz : (j:ℝ) + 1 ≤ D8.zGrade γ.1.1.2 := by exact_mod_cast hz
  have hm := hb.trans (mul_le_mul_of_nonneg_right hjz (by positivity))
  have hx := mul_le_mul_of_nonneg_left hm (norm_nonneg (cofactor hd Q ε h p x w η a θ γ l))
  rw [mul_one] at hx
  exact hx.trans_eq (by ring)

open scoped ComplexConjugate

lemma sum_norm_lower {α : Type} (s : Finset α) (f : α → ℂ) (i : α)
    (hi : i ∈ s) (h : ∀ j ∈ s, 0 ≤ (f j * conj (f i)).re) :
    ‖f i‖ ≤ ‖∑ j ∈ s, f j‖ := by
  rcases eq_or_ne (f i) 0 with he | he
  · rw [he, norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  calc
    _ = (f i * conj (f i)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
    _ ≤ ∑ j ∈ s, (f j * conj (f i)).re := single_le_sum (f := fun j => (f j * conj (f i)).re) h hi
    _ = ((∑ j ∈ s, f j) * conj (f i)).re := by rw [sum_mul, Complex.re_sum]
    _ ≤ ‖(∑ j ∈ s, f j) * conj (f i)‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj]

end CritFPTAS.CA1V2J.P16.P16K.P2cx.Binary

namespace CritFPTAS.CA1V2J.P16.P16K.P2cx
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.W2 Classical
open scoped ComplexConjugate

set_option maxHeartbeats 300000
set_option autoImplicit false

/-! ## Isolating two matrix outputs

Taking a second difference in the forbidden darts removes every term
which carries only one of the two outputs. No estimate is needed on
those terms, even if they have the same time support and both grades.
The same dart may be used twice to recover the one-dart test.
-/

section Pair
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "τ" => (D0.tube hd ε h)
local notation "W" => (optW hd Q ε h p x w η a 1 1 0 θ)
local notation "F" => (optF hd Q ε h p x w)
local notation "D" => (optQ hd Q ε h p x w)
local notation "S" => (slice hd Q ε h p x w η a θ)

def pairSlice (q r : D8.Dart x) (A : Finset (Fin (x.t + 1))) (k j : ℕ) : ℂ :=
  ∑ γ ∈ (univ : Finset Γ).filter (fun γ =>
    q ∈ D γ ∧ r ∈ D γ ∧ F γ = A ∧ altAgy.degTotal (D8.uGrade γ.1.1.2) = k),
    if D8.zGrade γ.1.1.2 = j then W γ else 0

lemma pairSlice_eq (q r : D8.Dart x) (A : Finset (Fin (x.t + 1))) (k j : ℕ) :
    pairSlice hd Q ε h p x w η a θ q r A k j =
      S {q} A k j + S {r} A k j - S {q,r} A k j := by
  simp only [pairSlice, slice, Series.atom, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun γ _ => ?_
  by_cases hq : q ∈ D γ <;> by_cases hr : r ∈ D γ <;>
    simp [disjoint_insert_right, hq, hr]

theorem pairSlice_le (h₂ : P2)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (q r : D8.Dart x) {A : Finset (Fin (x.t + 1))} (hA : A ≠ ∅)
    {k : ℕ} (hk : k < 4) (j : ℕ) :
    ‖pairSlice hd Q ε h p x w η a θ q r A k j‖ ≤ 5 / τ ^ k / (Real.exp τ) ^ j := by
  have he (u : D8.Dart x) := single_slice_le hd Q ε h p x w η a θ h₂ hx ht hn hw hm hη u hA hk j
  have htube := D0.tube_pos hd ε h
  have hp : ‖S {q,r} A k j‖ ≤ 3 / τ ^ k / (Real.exp τ) ^ j := by
    rcases eq_or_ne q r with rfl | hqr
    · rw [insert_eq_of_mem (mem_singleton_self q)]
      exact (he _).trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
    have hs := p2_forces_slices hd Q ε h p x w η a θ h₂ hx ht hn hw hm hη {q,r} hk j
    rw [card_pair hqr, show (2:ℝ)^2 - 1 = 3 by norm_num] at hs
    have hmem : A ∈ (univ : Finset (Finset (Fin (x.t + 1)))).erase ∅ :=
      mem_erase.mpr ⟨hA, mem_univ _⟩
    refine le_trans ?_ ((single_le_sum (f := fun B =>
      ‖S {q,r} B k j‖ * Real.exp (δK hd ε h * B.card))
      (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hmem).trans hs)
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))
  rw [pairSlice_eq]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add (he q) (he r))) hp).trans_eq ?_)
  ring

def PairCoherent (q r : D8.Dart x) (γ : Γ) : Prop :=
  ∀ β : Γ, q ∈ D β → r ∈ D β → F β = F γ →
    altAgy.degTotal (D8.uGrade β.1.1.2) = 3 →
    D8.zGrade β.1.1.2 = D8.zGrade γ.1.1.2 → 0 ≤ (W β * conj (W γ)).re

lemma pairCoherent_le (q r : D8.Dart x) (γ : Γ) (hq : q ∈ D γ) (hr : r ∈ D γ)
    (hk : altAgy.degTotal (D8.uGrade γ.1.1.2) = 3)
    (hi : PairCoherent hd Q ε h p x w η a θ q r γ) :
    ‖W γ‖ ≤ ‖pairSlice hd Q ε h p x w η a θ q r (F γ) 3 (D8.zGrade γ.1.1.2)‖ := by
  let f (β : Γ) := if D8.zGrade β.1.1.2 = D8.zGrade γ.1.1.2 then W β else 0
  have he : f γ = W γ := if_pos rfl
  unfold pairSlice
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) he.symm)) (Binary.sum_norm_lower _ f γ ?_ ?_)
  · exact mem_filter.mpr ⟨mem_univ _, hq, hr, rfl, hk⟩
  · intro β hβ
    obtain ⟨_, hq', hr', hf, hk'⟩ := mem_filter.mp hβ
    rw [he]
    unfold f
    split
    · exact hi β hq' hr' hf hk' (by assumption)
    · simp

end Pair

def CheckedLinks {d : ℕ} (hd : 2 ≤ d) (T : Binary.Test d) (ε : ℝ) (h : 0 < ε) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ (j : ℕ) (_ : N ≤ j) (m : ℕ) (Q : Quadrature d m) (p : Par) (x : Instc d)
      (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
      (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
      (q r : D8.Dart x) (γ : OptComp hd Q ε h p x w)
      (l : P7.Occ x γ.1.1.2) (i : D6.Index d x.t),
    OK (plan hd Q ε h).K ε p x ∧ x.t < x.P.S.card ∧
    x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧ η.1 ∈ indepSets x.P.G x.P.S ∧
    q ∈ optQ hd Q ε h p x w γ ∧ r ∈ optQ hd Q ε h p x w γ ∧
    altAgy.degTotal (D8.uGrade γ.1.1.2) = 3 ∧
    PairCoherent hd Q ε h p x w η a θ q r γ ∧
    T (plan hd Q ε h) p x w η ((P7.ordered x γ.1.1.2).get l) i j ∧
    c ≤ ‖Binary.cofactor hd Q ε h p x w η a θ γ l‖

attribute [local irreducible] D0.tube D0.variation in
set_option maxHeartbeats 650000 in
theorem not_p2_of_checkedLinks {d : ℕ} (hd : 2 ≤ d) (T : Binary.Test d)
    (ε : ℝ) (h : 0 < ε) (c : ℝ) (hc : 0 < c)
    (hT : ∀ {m : ℕ} (Q : Quadrature d m), Binary.Checks hd (plan hd Q ε h) T)
    (H : CheckedLinks hd T ε h c) : ¬ P2 := by
  intro h₂
  let τ := D0.tube hd ε h
  have hτ : 0 < τ := D0.tube_pos hd ε h
  have he := tendsto_pow_const_div_const_pow_of_one_lt 1 (Real.one_lt_exp_iff.mpr hτ)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (he.eventually (eventually_lt_nhds (show 0 < c * τ^3 / 10 by positivity)))
  obtain ⟨j, hj, m, Q, p, x, w, η, a, θ, q, r, γ, l, i, hx, hn, hw, hm, hη, hq, hr, hk, hi, hrow, hb⟩ :=
    H N
  have ht := horizon_of_dart hd Q ε h p x w γ hq
  have hl := Binary.link_cost hd Q ε h p x w η a θ γ l i j
    (hT Q p x w η _ i j hrow)
  let n := D8.zGrade γ.1.1.2
  have hbound := pairSlice_le hd Q ε h p x w η a θ h₂ hx (by omega) hn hw hm hη q r
    (optF_nonempty hd Q ε h p x w γ).ne_empty (by decide : 3 < 4) n
  have hW := (pairCoherent_le hd Q ε h p x w η a θ q r γ hq hr hk hi).trans hbound
  have hu : c ≤ 2 * (n:ℝ) * (5 / τ^3 / Real.exp τ ^ n) :=
    (hb.trans hl.2).trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have hf := hN n (hj.trans ((Nat.le_succ _).trans hl.1))
  rw [pow_one] at hf
  field_simp at hu hf
  nlinarith only [hu, hf]

/-- A witness only has to control other terms using both outputs. -/
def CoherentLinks := CheckedLinks (le_refl 2) Binary.Crosses

theorem not_p2_of_coherentLinks (ε : ℝ) (h : 0 < ε) (c : ℝ) (hc : 0 < c)
    (H : CoherentLinks ε h c) : ¬ P2 := by
  refine not_p2_of_checkedLinks (le_refl 2) Binary.Crosses ε h c hc ?_ H
  intro m Q
  exact Binary.checks_crosses _ (Binary.min_gap Q ε h)

end CritFPTAS.CA1V2J.P16.P16K.P2cx
