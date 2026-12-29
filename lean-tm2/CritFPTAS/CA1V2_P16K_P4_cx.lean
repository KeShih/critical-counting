import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P4
import CritFPTAS.CA1V2_P16K_P1a_cx
import CritFPTAS.CA1V2_P16K_P1b_cx
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand

/-!
# P16K, P4. A rooted count at the installed prices

The frozen P4 is false. In the node scratch directory, the module
`CA1V2_P16K_P4_cx_Refute` proves `StopTest.not_p4`. An isolated forward
transition can finish as a CD word with a nonzero scalar. A long stretch of
these words can precede just one marked wall. On the vacant binary tree each
stop can carry a large power of z at fixed input degree.

The reduction `p4_proof_cx` is conditional, so its three hypotheses cannot
hold together. The proposed replacement `P4cx.Paid.Estimate` below allows
a common payment for a placement. The proof `P4cx.Paid.fineCoreInterior`
assembles it with P2 and P3a. Establishing that estimate is a separate problem.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 4096

namespace P4cx
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "Γ₀" => (altOpusPI.Γ_PI hd ε h)
local notation "E₀" => (D0.envelope hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "L₀" => (plan hd Q ε h)

section Prices

theorem reserve_lower : (4 : ℝ) ^ D0.padding hd ε ≤ D0.reserve hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs := D0.small_pos hd h
  unfold D0.reserve
  refine (pow_le_pow_left₀ (by norm_num) (show (4 : ℝ) ≤ d + 2 by linarith) _).trans ?_
  apply le_mul_of_one_le_left (by positivity)
  repeat' apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

theorem base_lower : 64 ≤ D0.base0 hd ε h := by
  have ht := D0.tagPrice_pos hd (D0.small hd ε)
  have hr : 64 ≤ D0.reserve hd ε h :=
    calc (64 : ℝ) = 4 ^ (3 : ℕ) := by norm_num
         _ ≤ 4 ^ D0.padding hd ε :=
           pow_le_pow_right₀ (by norm_num) (by unfold D0.padding; omega)
         _ ≤ _ := reserve_lower hd ε h
  unfold D0.base0
  linarith [Nat.cast_nonneg (α := ℝ) d, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]

theorem envelope_le : 1 + E₀ ≤ Γ₀ :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem Γ_pos : 0 < Γ₀ := zero_lt_one.trans_le (altOpusPI.one_le_Γ_PI hd ε h)

/-- Every degree after the distinguished mark can pay this much, with
a further geometric factor of one half. This includes permanent marks. -/
def budget : ℝ := 64 * Γ₀ * E₀

lemma budget_pos : 0 < budget hd ε h := by
  have := Γ_pos hd ε h
  have := D0.envelope_pos hd ε h
  unfold budget
  positivity

lemma tube_envelope : r₀ * E₀ ≤ a₀ / 2 := by
  have ha := (D0.activity hd ε h).choose_spec.1
  have he := D0.envelope_pos hd ε h
  refine (mul_le_mul_of_nonneg_right (altOpusPI.tube_le_act_now hd ε h) he.le).trans ?_
  unfold Copies.divisor
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (D0.auxPrice d (D0.small hd ε)))]

lemma permanent_cap : a₀ * Γ₀ * c₀ ≤ 1 / 128 := by
  have ht := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hg := Γ_pos hd ε h
  have hb := base_lower hd ε h
  have hcap : a₀ ≤ min (D0.small hd ε) (min (τ₀).q (τ₀).ρ) / (2 * Γ₀) :=
    altAgy.activity_le_reference hd ε h
  have hr : a₀ * (2 * Γ₀) ≤ (τ₀).ρ :=
    ((le_div_iff₀ (by positivity)).mp hcap).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  unfold altCore.cperm
  rw [← div_eq_mul_inv, div_le_div_iff₀
    (mul_pos (zero_lt_one.trans_le (D0.base0_ge hd ε h)) ht) (by norm_num)]
  nlinarith only [hr, mul_le_mul_of_nonneg_right hb ht.le]

theorem prices :
    2 * r₀ * budget hd ε h ≤ 1 / 2 ∧ r₀ * c₀ * budget hd ε h ≤ 1 / 2 := by
  have hg := Γ_pos hd ε h
  have hc := altCore.cperm_pos hd ε h
  have hmul := mul_le_mul_of_nonneg_right (tube_envelope hd ε h) hg.le
  unfold budget
  constructor
  · linarith only [hmul, altOpusPI.act_mul_Γ_PI hd ε h]
  · linarith only [mul_le_mul_of_nonneg_right hmul hc.le, permanent_cap hd ε h]

attribute [local irreducible] D0.tube D0.variation budget altCore.cperm

set_option maxHeartbeats 550000 in
theorem pay {k q n : ℕ} (hq : 1 ≤ q) (hdg : k + q ≤ n) :
    2 ^ (q - 1) * (r₀ ^ n * c₀ ^ k) * budget hd ε h ^ (n - 1) ≤
      r₀ * (1 / 2) ^ (n - 1) := by
  have hp := prices hd ε h
  have hr := D0.tube_pos hd ε h
  have hc := altCore.cperm_pos hd ε h
  have hb := budget_pos hd ε h
  have h1 : r₀ * budget hd ε h ≤ 1 / 2 := by
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2)) hb.le).trans hp.1
  let b := budget hd ε h
  have h2 : n - 1 = q - 1 + k + (n - (k + q)) := by omega
  calc
    _ = r₀ * ((2 * r₀ * b) ^ (q - 1) * (r₀ * c₀ * b) ^ k *
        (r₀ * b) ^ (n - (k + q))) := by
      rw [h2, show r₀ ^ n = r₀ ^ (q - 1 + k + (n - (k + q)) + 1) by
        congr 1; omega]
      simp only [b, pow_add, pow_one, mul_pow]
      ring
    _ ≤ r₀ * ((1/2) ^ (q - 1) * (1/2) ^ k * (1/2) ^ (n - (k + q))) := by
      dsimp only [b]
      gcongr
      · exact hp.1
      · exact hp.2
    _ = _ := by rw [h2, pow_add, pow_add]

end Prices

/-- The marked time is compulsory, so there is no factor two at degree one. -/
theorem marked_subsets {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (S M : Finset ι)
    (hj : j ∈ M) {W : ℝ} (hW : 0 ≤ W) :
    (∑ A : Finset ι, if j ∈ A ∧ S ⊆ A ∧ A ⊆ M then W else 0) ≤
      2 ^ (M.card - 1) * W := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hW
  have hcard : (univ.filter fun A : Finset ι => j ∈ A ∧ S ⊆ A ∧ A ⊆ M).card ≤
      (M.erase j).powerset.card := by
    refine card_le_card_of_injOn (fun A => A.erase j) ?_ ?_
    · intro A hA
      exact mem_powerset.mpr (erase_subset_erase _ (mem_filter.mp hA).2.2.2)
    · intro A hA B hB he
      have hi := congrArg (insert j) he
      rwa [insert_erase (mem_filter.mp hA).2.1, insert_erase (mem_filter.mp hB).2.1] at hi
  rw [card_powerset, card_erase_of_mem hj] at hcard
  exact_mod_cast hcard


section Components

variable (p : Par) (x : Instc d) (w : Word d x.t)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)

def degree (γ : Ω₀) : ℕ := altAgy.degTotal (D8.uGrade ((C₀).get γ.1))

lemma degree_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) (γ : Ω₀) :
    (sigC hd Q ε h p x w γ).card + (marksC hd Q ε h p x w γ).card ≤
      degree hd Q ε h p x w γ := by
  refine (Copies.marked_degree hd Q ε h p x w hx (x.P.sdl_bareLive_of_live w hw) γ.1).trans ?_
  unfold degree altAgy.degTotal
  omega

attribute [local irreducible] D0.tube D0.variation in
lemma mon_le (u : U3) (hu : ∀ j, ‖u j‖ ≤ r₀) (k : A3) :
    ‖mon k u‖ ≤ r₀ ^ altAgy.degTotal k := by
  have hr := D0.tube_pos hd ε h
  unfold mon altAgy.degTotal
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
  gcongr <;> exact hu _

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ)

/-- The price outside the stopped rows. Keep the matrix test so that
placements with repeated output darts are discarded before counting. -/
def outside (γ : Ω₀) : ℝ :=
  let c := (C₀).get γ.1
  Real.exp r₀ ^ D8.zGrade c * ‖Readers.outer L₀ p x w c η a‖ *
    ‖(if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0)‖ *
    Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
    2 ^ (dts hd Q ε h p x w γ.1).card

lemma outside_nonneg (γ : Ω₀) : 0 ≤ outside hd Q ε h p x w η a γ := by
  unfold outside
  dsimp only
  positivity

def cost (γ : Ω₀) : ℝ :=
  outside hd Q ε h p x w η a γ *
    ‖altAgy.unitStoppedRows L₀ p x w ((C₀).get γ.1) hd η v‖

theorem cost_nonneg (γ : Ω₀) : 0 ≤ cost hd Q ε h p x w η a v γ :=
  mul_nonneg (outside_nonneg hd Q ε h p x w η a γ) (norm_nonneg _)

private lemma strip {u z s : ℂ} {r t : ℝ} (hu : ‖u‖ ≤ r) (hz : ‖z‖ ≤ t)
    (hs : ‖s‖ ≤ 1) (f g y : ℂ) (e l : ℝ) (he : 0 ≤ e) (hl : 0 ≤ l) :
    ‖u * z * (f * (g * y)) * s‖ * e * l ≤ r * (t * ‖f‖ * ‖g‖ * e * l * ‖y‖) := by
  have hr := (norm_nonneg _).trans hu
  have hpre := mul_le_mul hu hz (norm_nonneg _) hr
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) hs) he) hl).trans ?_
  rw [norm_mul, norm_mul u]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpre (norm_nonneg _)) he) hl).trans_eq ?_
  simp only [norm_mul]
  ring

theorem WC_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : U3) (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (θ : Fin x.t → Fin m) (γ : Ω₀) :
    WC hd Q ε h p x w η a u z v θ γ ≤
      r₀ ^ degree hd Q ε h p x w γ * cost hd Q ε h p x w η a v γ := by
  let c := (C₀).get γ.1
  have hmon := mon_le hd ε h u hu (D8.uGrade c)
  have hzp : ‖z ^ D8.zGrade c‖ ≤ Real.exp r₀ ^ D8.zGrade c := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hscalar := Copies.scalar_bound Q L₀ p x.P w hd θ c
  unfold WC
  rw [altAgy.raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw γ.1]
  unfold altAgy.rawExact degree cost outside
  exact strip hmon hzp hscalar _ _ _ _ _ (Real.exp_pos _).le (pow_nonneg (by norm_num) _)

/-- Pinned component loads after removal of the input and order variables.
The only degree dependence left outside the cost is a geometric weight. -/
def discount (k : ℕ) : ℝ := (1/2) ^ k / budget hd ε h ^ k

lemma discount_nonneg (k : ℕ) : 0 ≤ discount hd ε h k := by
  have := budget_pos hd ε h
  unfold discount
  positivity

def pinned (j : Fin x.t) (γ : Ω₀) : ℝ :=
  if j ∈ marksC hd Q ε h p x w γ then
    discount hd ε h (degree hd Q ε h p x w γ - 1) * cost hd Q ε h p x w η a v γ else 0

theorem marked_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : U3) (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (θ : Fin x.t → Fin m) (j : Fin x.t) :
    markedAtC hd Q ε h p x w η a u z v θ c₀ j ≤
      r₀ * ∑ γ, pinned hd Q ε h p x w η a v j γ := by
  unfold markedAtC
  rw [Finset.mul_sum]
  refine sum_le_sum fun γ _ => ?_
  unfold pinned
  by_cases hj : j ∈ marksC hd Q ε h p x w γ
  · rw [if_pos hj]
    have hc := altCore.cperm_pos hd ε h
    have hb := budget_pos hd ε h
    have hm := pay hd ε h (card_pos.mpr ⟨j,hj⟩) (degree_le hd Q ε h p x w hx hw γ)
    have h0 := mul_nonneg (WC_nonneg hd Q ε h p x w η a u z v θ γ)
      (pow_nonneg hc.le (sigC hd Q ε h p x w γ).card)
    refine (marked_subsets j _ _ hj h0).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (WC_le hd Q ε h p x w η a v hx hw u hu z hz θ γ) (pow_nonneg hc.le _))
      (by positivity)).trans ?_
    have h1 := (le_div_iff₀ (pow_pos hb _)).mpr hm
    have h2 := mul_le_mul_of_nonneg_right h1 (cost_nonneg hd Q ε h p x w η a v γ)
    unfold discount
    convert h2 using 1 <;> ring
  · rw [if_neg hj, mul_zero]
    exact le_of_eq (sum_eq_zero fun A _ => if_neg fun hA => hj (hA.2.2 hA.1))

end Components


section Forecast

variable (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status D₀))
local notation "C₁" => (altAgyR2.C_chan hd ε h)
local notation "W₀" => (altNamed.Wone hd Q ε h p x w η)
local notation "S₀" => (altAgyR2.bStat hd Q ε h p x w η)

/-- Static, fluctuating and boundary names share a single square budget. -/
def name (i : Fin x.t) : ℝ := max (W₀ i) (max (S₀ i) (altAgyR2.bWall x w i))

theorem name_nonneg (i : Fin x.t) : 0 ≤ name hd Q ε h p x w η i :=
  (altNamed.Wone_nonneg hd Q ε h p x w η i).trans (le_max_left _ _)

theorem name_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (a : D7.Cover L₀ p x) :
    ∑ i, name hd Q ε h p x w η i ^ 2 ≤ 2 * Γ₀ * scoreE hd Q ε h p x w η a := by
  have hw₀ := altNamed.envelope_paid hd Q ε h p x ht w hw η a
  have hs₀ := (altAgyR2.bStat_paid1 hd Q ε h p x ht w hw η a).2
  have hb₀ := (altAgyR2.bWall_paid1 hd Q ε h p x w hw η a).2
  have hmax (r s : ℝ) : max r s ^ 2 ≤ r ^ 2 + s ^ 2 := by
    rcases le_total r s with hi | hi
    · rw [max_eq_right hi]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hi]
      exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ ∑ i, (W₀ i ^ 2 + (S₀ i ^ 2 + altAgyR2.bWall x w i ^ 2)) :=
        sum_le_sum fun i _ => (hmax _ _).trans (add_le_add le_rfl (hmax _ _))
    _ ≤ E₀ * scoreE hd Q ε h p x w η a +
        (scoreE hd Q ε h p x w η a + scoreE hd Q ε h p x w η a) := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add hw₀ (add_le_add hs₀ hb₀)
    _ = (E₀ + 2) * scoreE hd Q ε h p x w η a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [envelope_le hd ε h, D0.envelope_pos hd ε h])
      (P4R.scoreE_nonneg hd Q ε h p x w η a)

lemma actual_stat (i : D6.Index d x.t) (hs : (F₀).stat i = true) :
    (D6.actual x w L₀ (D₀).status).stat i = true := by
  change decide (D6.weight x w i (D6.physical x w i) = 1) = true
  apply decide_eq_true
  change decide (D6.weight x w i (D6.book x w i) = 1) = true at hs
  have he := of_decide_eq_true hs
  cases hp : D6.physical x w i with
  | none => rfl
  | some label =>
    rwa [D6.book_weight, D6.physical_placed x w i label hp] at he

variable (c : List (Part d x.t))

/-- A named occurrence. The order index is kept, even for equal row values. -/
def IsRoot (i : Fin x.t) (o : P7.Occ x c) (b : D6.Index d x.t) : Prop :=
  let e := (P7.ordered x c).get o
  e.2.1.ch = .fore ∧ e.2.1.term ≠ .z4 ∧ D6.index x e.1 e.2 = some b ∧
    b ∈ ConcreteD.rowsV d x.t 1 (D0.roles d) ∧ (F₀).F.pos b = (Fin.rev i).val

/-- Keep the level bonus when removing a non-static named row. Removing
a static row at a missing physical slot must not create a spurious term. -/
def rootPrice (o : P7.Occ x c) (b : D6.Index d x.t) : ℝ :=
  let e := (P7.ordered x c).get o
  if altAgy.unitFixedRow L₀ p x w hd η e = 0 then 0 else
  if (F₀).stat b then Real.exp (D0.small hd ε * (b.len : ℝ)) else
    (match e.2.1.term with
      | .n16A r => Real.exp (-((D0.stops hd ε h).δW * r))
      | .n16E r => Real.exp (-((D0.stops hd ε h).δW * r))
      | _ => 1) * Real.exp (D0.small hd ε * (b.len : ℝ) / 2)

lemma rootPrice_nonneg (o : P7.Occ x c) (b : D6.Index d x.t) :
    0 ≤ rootPrice hd Q ε h p x w η c o b := by
  unfold rootPrice
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · cases ((P7.ordered x c).get o).2.1.term <;> positivity


theorem forecast_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {i : Fin x.t} {o : P7.Occ x c} {b : D6.Index d x.t}
    (ho : IsRoot hd Q ε h p x w η c i o b) :
    ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get o)‖ ≤
      rootPrice hd Q ε h p x w η c o b * (C₁ * name hd Q ε h p x w η i) := by
  obtain ⟨hch,hz,hi,hiV,hpiv⟩ := ho
  have hn := name_nonneg hd Q ε h p x w η i
  have hc := altAgyR2.C_chan_pos hd ε h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : altAgy.entryTotal L₀ p x w c hd η 0 (fun _ => ∅) o =
      altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get o) := by
    rw [altAgy.entryTotal, if_neg, mul_one]
    exact fun hm => hz (mem_filter.mp hm).2.2.1
  unfold rootPrice
  dsimp only
  split
  · rename_i heq
    rw [heq, norm_zero, zero_mul]
  split
  · rename_i hs
    have hh := altAgyR2.entryTotal_fore_stat_le_bStat hd Q ε h p x ht w hw
      c η 0 (fun _ => ∅) o hch hz hi hiV (actual_stat hd Q ε h p x w η b hs) hs hpiv
    rw [he, Real.exp_neg, inv_mul_eq_div, div_le_iff₀' (Real.exp_pos _)] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hsc : ((d : ℝ) - 1) * Real.sqrt (altAgyR2.statConst hd ε h) ≤ C₁ := by
      refine le_trans ?_ (altAgyR2.C_fore_stat_le_C_chan hd ε h)
      exact le_mul_of_one_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (Real.one_le_sqrt.mpr (by norm_num))
    exact mul_le_mul hsc ((le_max_left _ _).trans (le_max_right _ _))
      (altAgyR2.bStat_nonneg hd Q ε h p x w η i) hc.le
  · rename_i hs
    have hiL : b ∈ ConcreteD.rowsL F₀ := mem_filter.mpr ⟨hiV, Bool.eq_false_iff.mpr hs⟩
    have hh := altAgyR2.entryTotal_fore_nonstat_le_Wone hd Q ε h p x w hw
      c η 0 (fun _ => ∅) o hch hz hi hiL hpiv
    rw [he] at hh
    have hp := mul_le_mul (altAgyR2.C_fore_W_le_C_chan hd ε h)
      (show W₀ i ≤ name hd Q ε h p x w η i from le_max_left _ _)
      (altNamed.Wone_nonneg hd Q ε h p x w η i) hc.le
    refine hh.trans ?_
    cases ((P7.ordered x c).get o).2.1.term <;> simp only <;>
      rw [mul_assoc ((d : ℝ) - 1), mul_comm ((d : ℝ) - 1), mul_assoc] <;>
      exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Removing one occurrence leaves all change probabilities evaluated
with the original complete delivery list. -/
def rest (v : ℂ) (o : P7.Occ x c) : ℝ :=
  (∏ k ∈ univ.erase o, ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get k)‖) *
    ‖∏ j ∈ P7.activeReaders L₀ p x w c hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)),
      ∑ B ∈ (D8.roots L₀ x (P7.reader x w c hd j)).powerset,
        (D8.stoppedProb L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B : ℂ) *
          altAgy.unitChange L₀ p x η (P7.reader x w c hd j) B v‖

lemma rest_nonneg (v : ℂ) (o : P7.Occ x c) : 0 ≤ rest hd Q ε h p x w η c v o :=
  mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

lemma stopped_eq (v : ℂ) (o : P7.Occ x c) :
    ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ =
      ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get o)‖ *
        rest hd Q ε h p x w η c v o := by
  unfold altAgy.unitStoppedRows altAgy.unitFixedProduct rest
  rw [norm_mul, norm_prod, ← mul_prod_erase _ _ (mem_univ o), mul_assoc]

end Forecast


section Rooted

variable (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "C₁" => (altAgyR2.C_chan hd ε h)
local notation "N₀" => (name hd Q ε h p x w η)
local notation "Z₀" => (cost hd Q ε h p x w η a v)

def hasForecast (γ : Ω₀) : Prop :=
  ∃ i o b, IsRoot hd Q ε h p x w η ((C₀).get γ.1) i o b

def hasWall (γ : Ω₀) : Prop :=
  ∃ i : Fin x.t, (Fin.rev i).val ∈ sigC hd Q ε h p x w γ

/-- The forecast transfer has one summand per possible root, with that
occurrence removed from the product. In the absence of such a row a
permanent site can pay for the entire component. -/
def transfer (γ : Ω₀) (i : Fin x.t) : ℝ :=
  let c := (C₀).get γ.1
  if hasForecast hd Q ε h p x w η γ then
    outside hd Q ε h p x w η a γ *
      ∑ o : P7.Occ x c, ∑ b : D6.Index d x.t,
        if IsRoot hd Q ε h p x w η c i o b then
          rootPrice hd Q ε h p x w η c o b * rest hd Q ε h p x w η c v o else 0
  else if (Fin.rev i).val ∈ sigC hd Q ε h p x w γ then
    Z₀ γ * Real.sqrt (SCB25.cPiB25 d)
  else 0

def remainder (γ : Ω₀) : ℝ :=
  if hasForecast hd Q ε h p x w η γ ∨ hasWall hd Q ε h p x w γ then 0 else Z₀ γ

lemma transfer_nonneg (γ : Ω₀) (i : Fin x.t) :
    0 ≤ transfer hd Q ε h p x w η a v γ i := by
  unfold transfer
  dsimp only
  split
  · refine mul_nonneg (outside_nonneg hd Q ε h p x w η a γ)
      (sum_nonneg fun o _ => sum_nonneg fun b _ => ?_)
    split
    · exact mul_nonneg (rootPrice_nonneg hd Q ε h p x w η _ o b)
        (rest_nonneg hd Q ε h p x w η _ v o)
    · exact le_rfl
  · split
    · exact mul_nonneg (cost_nonneg hd Q ε h p x w η a v γ) (Real.sqrt_nonneg _)
    · exact le_rfl

lemma remainder_nonneg (γ : Ω₀) : 0 ≤ remainder hd Q ε h p x w η a v γ := by
  unfold remainder
  split
  · exact le_rfl
  · exact cost_nonneg hd Q ε h p x w η a v γ

lemma transfer_forecast (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (γ : Ω₀)
    (hf : hasForecast hd Q ε h p x w η γ) :
    ∃ i, Z₀ γ ≤ transfer hd Q ε h p x w η a v γ i * (C₁ * N₀ i) := by
  let c := (C₀).get γ.1
  obtain ⟨i,o,b,ho⟩ := hf
  refine ⟨i, ?_⟩
  have ho' := forecast_le hd Q ε h p x w η c ht hw ho
  have hp := outside_nonneg hd Q ε h p x w η a γ
  have hc := mul_nonneg (altAgyR2.C_chan_pos hd ε h).le (name_nonneg hd Q ε h p x w η i)
  let f (l : P7.Occ x c) (k : D6.Index d x.t) :=
    if IsRoot hd Q ε h p x w η c i l k then
      rootPrice hd Q ε h p x w η c l k * rest hd Q ε h p x w η c v l else 0
  have hfn (l k) : 0 ≤ f l k := by
    unfold f
    split
    · exact mul_nonneg (rootPrice_nonneg hd Q ε h p x w η c l k)
        (rest_nonneg hd Q ε h p x w η c v l)
    · exact le_rfl
  have hsingle : f o b ≤ ∑ l, ∑ k, f l k :=
    (single_le_sum (f := f o) (fun _ _ => hfn _ _) (mem_univ b)).trans
      (single_le_sum (f := fun l => ∑ k, f l k)
        (fun _ _ => sum_nonneg fun _ _ => hfn _ _) (mem_univ o))
  have hf : hasForecast hd Q ε h p x w η γ := ⟨i,o,b,ho⟩
  unfold transfer
  dsimp only
  rw [if_pos hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsingle hp) hc)
  unfold cost
  rw [stopped_eq hd Q ε h p x w η c v o]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ho' (rest_nonneg hd Q ε h p x w η c v o)) hp).trans_eq ?_
  unfold f
  rw [if_pos ho]
  ring

lemma transfer_wall (γ : Ω₀) (hf : ¬ hasForecast hd Q ε h p x w η γ)
    (hb : hasWall hd Q ε h p x w γ) :
    ∃ i, Z₀ γ ≤ transfer hd Q ε h p x w η a v γ i * (C₁ * N₀ i) := by
  obtain ⟨i,hi⟩ := hb
  refine ⟨i, ?_⟩
  have hpm : (Fin.rev i).val ∈ permBare x.P w :=
    (mem_powerset.mp (Copies.signature hd Q ε h p x w γ.1).property) hi
  have hn : 1 / Real.sqrt (SCB25.cPiB25 d) ≤ N₀ i := by
    have hb : altAgyR2.bWall x w i ≤ N₀ i := (le_max_right _ _).trans (le_max_right _ _)
    rwa [altAgyR2.bWall, if_pos hpm] at hb
  have hc : 1 ≤ C₁ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd', altAgyR2.C_fore_z4_le_C_chan hd ε h]
  have hpi := Real.sqrt_pos.mpr (altAgyR2.cPiB25_pos d)
  have hni := hn.trans (le_mul_of_one_le_left (name_nonneg hd Q ε h p x w η i) hc)
  unfold transfer
  dsimp only
  rw [if_neg hf, if_pos hi, mul_assoc]
  exact le_mul_of_one_le_right (cost_nonneg hd Q ε h p x w η a v γ)
    ((div_le_iff₀' hpi).mp hni)

theorem cost_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (γ : Ω₀) :
    Z₀ γ ≤ (∑ i, transfer hd Q ε h p x w η a v γ i * (C₁ * N₀ i)) +
      remainder hd Q ε h p x w η a v γ := by
  have hp i : 0 ≤ transfer hd Q ε h p x w η a v γ i * (C₁ * N₀ i) :=
    mul_nonneg (transfer_nonneg hd Q ε h p x w η a v γ i)
      (mul_nonneg (altAgyR2.C_chan_pos hd ε h).le (name_nonneg hd Q ε h p x w η i))
  by_cases hr : hasForecast hd Q ε h p x w η γ ∨ hasWall hd Q ε h p x w γ
  · have he : ∃ i, Z₀ γ ≤ transfer hd Q ε h p x w η a v γ i * (C₁ * N₀ i) := by
      by_cases hf : hasForecast hd Q ε h p x w η γ
      · exact transfer_forecast hd Q ε h p x w η a v ht hw γ hf
      · exact transfer_wall hd Q ε h p x w η a v γ hf (hr.resolve_left hf)
    obtain ⟨i,hi⟩ := he
    exact (hi.trans (single_le_sum (fun i _ => hp i) (mem_univ i))).trans
      (le_add_of_nonneg_right (remainder_nonneg hd Q ε h p x w η a v γ))
  · rw [remainder, if_neg hr]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => hp i)

end Rooted


section Layers
variable (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ)

local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "C₁" => (altAgyR2.C_chan hd ε h)
local notation "N₀" => (name hd Q ε h p x w η)
local notation "Z₀" => (cost hd Q ε h p x w η a v)
local notation "Δ₀" => (degree hd Q ε h p x w)
local notation "ℰ" => (scoreE hd Q ε h p x w η a)
local notation "Π₀" => (altOpusPI.C_PI hd ε h)

def layer (k : ℕ) (j : Fin x.t) : Finset Ω₀ :=
  (univ.filter fun γ => j ∈ marksC hd Q ε h p x w γ).filter fun γ => Δ₀ γ - 1 = k

def total (k : ℕ) (j : Fin x.t) : ℝ :=
  ∑ γ ∈ layer hd Q ε h p x w k j, Z₀ γ

def kernel (k : ℕ) (j i : Fin x.t) : ℝ :=
  ∑ γ ∈ layer hd Q ε h p x w k j, transfer hd Q ε h p x w η a v γ i

def other (k : ℕ) (j : Fin x.t) : ℝ :=
  ∑ γ ∈ layer hd Q ε h p x w k j, remainder hd Q ε h p x w η a v γ

local notation "K₀" => (kernel hd Q ε h p x w η a v)
local notation "O₀" => (other hd Q ε h p x w η a v)
local notation "T₀" => (total hd Q ε h p x w η a v)

lemma kernel_nonneg (k : ℕ) (j i : Fin x.t) : 0 ≤ K₀ k j i :=
  sum_nonneg fun γ _ => transfer_nonneg hd Q ε h p x w η a v γ i

theorem total_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (k : ℕ) (j : Fin x.t) :
    T₀ k j ≤ C₁ * (∑ i, K₀ k j i * N₀ i) + O₀ k j := by
  unfold total
  refine (sum_le_sum fun γ _ => cost_le hd Q ε h p x w η a v ht hw γ).trans_eq ?_
  rw [sum_add_distrib, sum_comm]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold kernel
  rw [Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The input degree of a placement is finite, so this reindexing needs no
cutoff hypothesis and does not discard repeated placements. -/
theorem pinned_sum (j : Fin x.t) :
    (∑ γ, pinned hd Q ε h p x w η a v j γ) =
      ∑ k ∈ range (univ.sup Δ₀ + 1), discount hd ε h k * T₀ k j := by
  let s := univ.filter fun γ : Ω₀ => j ∈ marksC hd Q ε h p x w γ
  have hm : ∀ γ ∈ s, Δ₀ γ - 1 ∈ range (univ.sup Δ₀ + 1) := by
    intro γ _
    have hsup := le_sup (f := Δ₀) (mem_univ γ)
    exact mem_range.mpr (by omega)
  unfold pinned
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun γ => Δ₀ γ - 1) hm]
  refine sum_congr rfl fun k _ => ?_
  unfold total layer
  rw [Finset.mul_sum]
  exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]

/-- Available row and column mass at degree k+1. It leaves the full cost
of a stage at leading order, in addition to the channel price. -/
def allowance (k : ℕ) : ℝ :=
  altNamed.stageUnit d * Real.sqrt Γ₀ / 8 * budget hd ε h ^ k

lemma allowance_nonneg (k : ℕ) : 0 ≤ allowance hd ε h k := by
  have := altNamed.stageUnit_pos d
  have := budget_pos hd ε h
  unfold allowance
  positivity

lemma allowance_sq (k : ℕ) :
    2 * (C₁ ^ 2 * (allowance hd ε h k * allowance hd ε h k * (2 * Γ₀))) ≤
      (Π₀ / 4 * budget hd ε h ^ k) ^ 2 := by
  have hc := altAgyR2.C_chan_pos hd ε h
  have hm := pow_le_pow_left₀ hc.le (le_max_right (1 : ℝ) C₁) 2
  unfold allowance altOpusPI.C_PI
  simp only [mul_pow, div_pow]
  have hg := Real.sq_sqrt (Γ_pos hd ε h).le
  calc
    _ = C₁ ^ 2 * (altNamed.stageUnit d ^ 2 * Γ₀ ^ 2 / 16 * (budget hd ε h ^ k) ^ 2) := by
      linear_combination
        (C₁ ^ 2 * altNamed.stageUnit d ^ 2 * Γ₀ * (budget hd ε h ^ k) ^ 2 / 16) * hg
    _ ≤ (max 1 C₁) ^ 2 *
        (altNamed.stageUnit d ^ 2 * Γ₀ ^ 2 / 16 * (budget hd ε h ^ k) ^ 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

theorem layer_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (k : ℕ)
    (hrow : ∀ j, ∑ i, K₀ k j i ≤ allowance hd ε h k)
    (hcol : ∀ i, ∑ j, K₀ k j i ≤ allowance hd ε h k)
    (hother : ∑ j, O₀ k j ^ 2 ≤ (Π₀ / 4 * budget hd ε h ^ k) ^ 2 * ℰ) :
    ∑ j, T₀ k j ^ 2 ≤ (Π₀ / 2 * budget hd ε h ^ k) ^ 2 * ℰ := by
  let A := allowance hd ε h k
  let F := fun j => ∑ i, K₀ k j i * N₀ i
  have hA := allowance_nonneg hd ε h k
  have hscore := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hF : ∑ j, F j ^ 2 ≤ A * A * (2 * Γ₀ * ℰ) :=
    (altAgy.schur_sq_sum_le (K₀ k) N₀ hA hA (kernel_nonneg hd Q ε h p x w η a v k)
      (name_nonneg hd Q ε h p x w η) hrow hcol).trans
      (mul_le_mul_of_nonneg_left (name_sq hd Q ε h p x w η ht hw a) (mul_nonneg hA hA))
  have hnamed : 2 * (C₁ ^ 2 * ∑ j, F j ^ 2) ≤ (Π₀ / 4 * budget hd ε h ^ k) ^ 2 * ℰ := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    simp only [← mul_assoc]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (allowance_sq hd ε h k) hscore
  calc
    _ ≤ ∑ j, (2 * (C₁ ^ 2 * F j ^ 2) + 2 * O₀ k j ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      have hp : 0 ≤ T₀ k j := sum_nonneg fun γ _ => cost_nonneg hd Q ε h p x w η a v γ
      have htj : T₀ k j ≤ C₁ * F j + O₀ k j := total_le hd Q ε h p x w η a v ht hw k j
      exact (pow_le_pow_left₀ hp htj 2).trans (by nlinarith only [sq_nonneg (C₁ * F j - O₀ k j)])
    _ = 2 * (C₁ ^ 2 * ∑ j, F j ^ 2) + 2 * ∑ j, O₀ k j ^ 2 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (Π₀ / 4 * budget hd ε h ^ k) ^ 2 * ℰ +
        2 * ((Π₀ / 4 * budget hd ε h ^ k) ^ 2 * ℰ) :=
      add_le_add hnamed (mul_le_mul_of_nonneg_left hother (by norm_num))
    _ ≤ _ := by
      have he : 0 ≤ (Π₀ / 4 * budget hd ε h ^ k) ^ 2 * ℰ := mul_nonneg (sq_nonneg _) hscore
      linarith only [he]

/-- A permanent name exists exactly when the signature is nonempty.
The terminal position t cannot occur in a D8 signature. -/
lemma wall_iff (γ : Ω₀) :
    hasWall hd Q ε h p x w γ ↔ (sigC hd Q ε h p x w γ).Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨n,hn⟩
    have hlt : n < x.t := by
      unfold sigC Copies.signature at hn
      have ht := (mem_filter.mp hn).2
      split at ht
      · assumption
      · contradiction
    refine ⟨Fin.rev (⟨n,hlt⟩ : Fin x.t), ?_⟩
    simpa only [Fin.rev_rev] using hn

/-- In the first layer the chosen time is the only free mark and
the permanent fallback of the transfer is absent. -/
theorem first_layer (hx : OK (L₀).K ε p x) (hw : x.P.live w) {j : Fin x.t}
    {γ : Ω₀} (hγ : γ ∈ layer hd Q ε h p x w 0 j) :
    Δ₀ γ = 1 ∧ marksC hd Q ε h p x w γ = {j} ∧ sigC hd Q ε h p x w γ = ∅ := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hγ
  have hj := (mem_filter.mp hm).2
  have hp : 0 < (marksC hd Q ε h p x w γ).card := card_pos.mpr ⟨j,hj⟩
  have hdg := degree_le hd Q ε h p x w hx hw γ
  refine ⟨by omega, ?_, card_eq_zero.mp (by omega)⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    (by rw [card_singleton]; omega)).symm

/-- In a column one may charge a component only once, with an explicit
mark multiplicity. No extra factor of the horizon occurs here. -/
theorem column_eq (k : ℕ) (i : Fin x.t) :
    ∑ j, K₀ k j i =
      ∑ γ ∈ univ.filter (fun γ : Ω₀ => Δ₀ γ - 1 = k),
        ((marksC hd Q ε h p x w γ).card : ℝ) * transfer hd Q ε h p x w η a v γ i := by
  have he (j : Fin x.t) : K₀ k j i =
      ∑ γ ∈ univ.filter (fun γ : Ω₀ => Δ₀ γ - 1 = k),
        if j ∈ marksC hd Q ε h p x w γ then transfer hd Q ε h p x w η a v γ i else 0 := by
    unfold kernel layer
    rw [← sum_filter, Finset.filter_comm]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (univ.filter fun j => j ∈ marksC hd Q ε h p x w γ) =
    marksC hd Q ε h p x w γ by ext; simp]

/-- A component with any remaining mass outside the transfer has no
permanent labels. If it contains a change row it cannot be quiet. -/
theorem remainder_support (γ : Ω₀) (hne : remainder hd Q ε h p x w η a v γ ≠ 0) :
    ¬hasForecast hd Q ε h p x w η γ ∧ sigC hd Q ε h p x w γ = ∅ ∧
    (Fibre.quiet x ((D8.placements L₀ p x w).get γ.1) = true →
      altAgy.z4Free ((D8.placements L₀ p x w).get γ.1)) := by
  unfold remainder at hne
  split at hne
  · contradiction
  rename_i hneg
  obtain ⟨hf, hb⟩ := not_or.mp hneg
  rw [wall_iff, not_nonempty_iff_eq_empty] at hb
  refine ⟨hf,hb,fun hq => ?_⟩
  by_contra hz
  apply hne
  unfold cost
  rw [altAgy.unitStoppedRows_quiet_z4_eq_zero hd Q ε h p x w η v _ hq hz,
    norm_zero, mul_zero]

end Layers


/-- Sum the fixed-degree estimates without any dependence on the number
of degrees. Cauchy–Schwarz uses one geometric factor on each side. -/
theorem sum_degrees {ι : Type} [Fintype ι] {B C E : ℝ} (hb : 0 < B) (he : 0 ≤ E)
    (f : ℕ → ι → ℝ) (hf : ∀ k, ∑ j, f k j ^ 2 ≤ (C / 2 * B ^ k) ^ 2 * E)
    (n : ℕ) :
    ∑ j, (∑ k ∈ range n, ((1/2) ^ k / B ^ k) * f k j) ^ 2 ≤ C ^ 2 * E := by
  let q := fun k : ℕ => (1/2 : ℝ) ^ k
  let g := fun k j => f k j / B ^ k
  have hq k : 0 ≤ q k := by unfold q; positivity
  have hsum : ∑ k ∈ range n, q k ≤ 2 := by
    have hu := geom_sum_mul_neg (1/2 : ℝ) n
    change (∑ k ∈ range n, (1/2 : ℝ) ^ k) ≤ 2
    linarith only [hu, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hg (k) : ∑ j, g k j ^ 2 ≤ (C / 2) ^ 2 * E := by
    simp only [g, div_pow, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    exact (hf k).trans_eq (by ring)
  have hcs (j : ι) : (∑ k ∈ range n, (q k / B ^ k) * f k j) ^ 2 ≤
      2 * ∑ k ∈ range n, q k * g k j ^ 2 := by
    have hp k : 0 ≤ q k * g k j ^ 2 := mul_nonneg (hq k) (sq_nonneg _)
    have hsq k : (q k / B ^ k * f k j) ^ 2 ≤ q k * (q k * g k j ^ 2) :=
      le_of_eq (by unfold g; ring)
    exact (sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
      (fun k _ => hq k) (fun k _ => hp k) (fun k _ => hsq k)).trans
      (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun k _ => hp k))
  refine (sum_le_sum fun j _ => hcs j).trans ?_
  rw [← Finset.mul_sum, sum_comm]
  calc
    _ ≤ 2 * ∑ k ∈ range n, q k * ((C / 2) ^ 2 * E) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hg k) (hq k)
    _ ≤ 2 * (2 * ((C / 2) ^ 2 * E)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum
        (mul_nonneg (sq_nonneg _) he)) (by norm_num)
    _ = _ := by ring

/-- Quantifiers common to the remaining counts. There is no interpolation
input u or z and no quadrature assignment in any of them. -/
def Each (F : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (_ : Word d x.t) (_ : D6.Sample (plan hd Q ε h) p x)
    (_ : D7.Cover (plan hd Q ε h) p x) (_ : ℂ) (_ : ℕ), Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ a : D7.Cover (plan hd Q ε h) p x, ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
    ∀ k : ℕ, F hd Q ε h p x w η a v k

/-- Fix the location of the free mark and sum over all candidate names. -/
def Rows : Prop := Each fun hd Q ε h p x w η a v k =>
  ∀ j, ∑ i, kernel hd Q ε h p x w η a v k j i ≤ allowance hd ε h k

/-- Fix the name instead and count the possible marked times. -/
def Columns : Prop := Each fun hd Q ε h p x w η a v k =>
  ∀ i, ∑ j, kernel hd Q ε h p x w η a v k j i ≤ allowance hd ε h k

/-- The class without a usable ordinary forecast or permanent name. -/
def Other : Prop := Each fun hd Q ε h p x w η a v k =>
  ∑ j, other hd Q ε h p x w η a v k j ^ 2 ≤
    (altOpusPI.C_PI hd ε h / 4 * budget hd ε h ^ k) ^ 2 * scoreE hd Q ε h p x w η a

theorem pinned_sq (hrow : Rows) (hcol : Columns) (ho : Other)
    (p : Par) (x : Instc d) (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (w : Word d x.t) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover L₀ p x) (v : ℂ) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    ∑ j, (∑ γ, pinned hd Q ε h p x w η a v j γ) ^ 2 ≤
      altOpusPI.C_PI hd ε h ^ 2 * scoreE hd Q ε h p x w η a := by
  simp_rw [pinned_sum]
  exact sum_degrees (budget_pos hd ε h) (P4R.scoreE_nonneg hd Q ε h p x w η a)
    (total hd Q ε h p x w η a v)
    (fun k => layer_sq hd Q ε h p x w η a v (by omega) (x.P.sdl_bareLive_of_live w hw) k
      (hrow hd Q ε h p x hx ht hn w hw hm η hη a v hv k)
      (hcol hd Q ε h p x hx ht hn w hw hm η hη a v hv k)
      (ho hd Q ε h p x hx ht hn w hw hm η hη a v hv k)) _

end P4cx

theorem p4_proof_cx (hrow : P4cx.Rows) (hcol : P4cx.Columns) (ho : P4cx.Other) : P4 := by
  intro d m hd Q ε h p x hx ht hn u _ hu z _ hz v hv w hw hm η hη a θ
  have hs := P4cx.pinned_sq hd Q ε h hrow hcol ho p x hx ht hn w hw hm η hη a v hv
  have hpos := altCore.cperm_pos hd ε h
  calc
    _ ≤ ∑ j, (D0.tube hd ε h * ∑ γ, P4cx.pinned hd Q ε h p x w η a v j γ) ^ 2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀
        (P4R.markedAtC_nonneg hd Q ε h p x w η a u z v θ hpos.le j)
        (P4cx.marked_le hd Q ε h p x w η a v hx hw u hu z hz θ j) _
    _ ≤ _ := by
      simp only [mul_pow, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
      rw [show (plan hd Q ε h).K.ρu = D0.tube hd ε h from rfl]
      ring

/-!
## A variant with a common factor for the placement (combination.md, §2)

This changes the two component estimates only. Before dropping restrictions
on which components can occur together, pay a single factor (1+b)^N per
placement. Only N b is charged to the unmarked estimate. The same component
weights after this payment enter both estimates.

To keep the existing FineSys interface, add N independent choices of weight
b with empty signature, marks and singles. Summing over subsets supplies the
factor exactly. These choices cost zero at every marked site.
-/

namespace P4cx.Paid
set_option maxHeartbeats 1100000

section Lift
variable {α : Type} [DecidableEq α] (N : ℕ)

def expand (s : Finset (Finset α)) : Finset (Finset (α ⊕ Fin N)) :=
  (s ×ˢ (univ : Finset (Fin N)).powerset).image fun q => q.1.disjSum q.2

lemma expand_sum (s : Finset (Finset α)) (W : α → ℝ) (b : ℝ) :
    ∑ S ∈ expand N s, ∏ i ∈ S, Sum.elim W (fun _ => b) i =
      (∑ ρ ∈ s, ∏ γ ∈ ρ, W γ) * (1 + b) ^ N := by
  have hinj : Function.Injective
      (fun q : Finset α × Finset (Fin N) => q.1.disjSum q.2) := by
    rintro ⟨A,B⟩ ⟨C,D⟩ he
    simpa only [disjSum_inj, Prod.mk.injEq] using he
  have hprod : ∑ T ∈ (univ : Finset (Fin N)).powerset, ∏ _i ∈ T, b = (1 + b) ^ N := by
    rw [← Finset.prod_one_add (f := fun _ => b)]
    simp
  rw [expand, sum_image hinj.injOn, sum_product, Finset.sum_mul]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← hprod, Finset.mul_sum]
  exact sum_congr rfl fun T _ => prod_disjSum _ _ _

omit [DecidableEq α] in
lemma extend_union {β : Type} [DecidableEq β] (ρ : Finset α) (T : Finset (Fin N))
    (f : α → Finset β) :
    (ρ.disjSum T).biUnion (Sum.elim f fun _ => ∅) = ρ.biUnion f := by
  ext i
  constructor
  · intro hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    cases a with
    | inl a => exact mem_biUnion.mpr ⟨a, inl_mem_disjSum.mp ha, hi⟩
    | inr a => exact False.elim (notMem_empty _ hi)
  · intro hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨Sum.inl a, inl_mem_disjSum.mpr ha, hi⟩

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {d t : ℕ} {P : DirectedProblem V d} {w : Word d t} {Z : Finset ι → ℂ}
  {R : Witness.Sig (permBare P w) → Copies.Key d t → Finset ι → ℂ} {δ : ℝ}
  (S : altCore.FineSys P w Z R δ) (W : S.Γ → ℝ) (b : ℝ) (hw : ∀ γ, 0 ≤ W γ) (hb : 0 ≤ b)
  (hdom : ∀ D k, Connected.cost Z (R D k) δ ≤ (∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, W γ) * (1+b)^N)

def lift : altCore.FineSys P w Z R δ where
  Γ := S.Γ ⊕ Fin N
  marks := Sum.elim S.marks fun _ => ∅
  singles := Sum.elim S.singles fun _ => ∅
  sig := Sum.elim S.sig fun _ => ∅
  W := Sum.elim W fun _ => b
  W_nonneg := by rintro (γ|i); exact hw γ; exact hb
  singles_sub := by rintro (γ|i); exact S.singles_sub γ; exact subset_rfl
  cls D k := expand N (S.cls D k)
  cls_sep := by
    intro D k ρ hρ
    obtain ⟨⟨A,T⟩,hAT,rfl⟩ := mem_image.mp hρ
    rintro (a|i) ha (c|j) hc hne
    · exact S.cls_sep D k A (mem_product.mp hAT).1 a (inl_mem_disjSum.mp ha)
        c (inl_mem_disjSum.mp hc) (fun he => hne (congrArg Sum.inl he))
    all_goals simp
  cls_sig := by
    intro D k ρ hρ
    obtain ⟨⟨A,T⟩,hAT,rfl⟩ := mem_image.mp hρ
    exact (S.cls_sig D k A (mem_product.mp hAT).1).trans (extend_union N A T S.sig).symm
  cls_allows := by
    intro D k ρ hρ J
    obtain ⟨⟨A,T⟩,hAT,rfl⟩ := mem_image.mp hρ
    rw [extend_union, extend_union]
    exact S.cls_allows D k A (mem_product.mp hAT).1 J
  cls_key := by
    intro D k k' ρ hρ hρ'
    obtain ⟨⟨A,T⟩,hAT,rfl⟩ := mem_image.mp hρ
    obtain ⟨⟨B,U⟩,hBU,he⟩ := mem_image.mp hρ'
    have hBA : B = A := (disjSum_inj.mp he).1
    subst B
    exact S.cls_key D k k' A (mem_product.mp hAT).1 (mem_product.mp hBU).1
  dom := fun D k => (hdom D k).trans_eq (expand_sum N (S.cls D k) W b).symm

lemma unmarked (c : ℝ) :
    (lift N S W b hw hb hdom).unmarked c =
      (∑ γ, if S.singles γ = ∅ then W γ * c ^ (S.sig γ).card else 0) + N * b := by
  refine (Fintype.sum_sum_type (fun γ : S.Γ ⊕ Fin N =>
    if Sum.elim S.singles (fun _ => ∅) γ = ∅ then
      Sum.elim W (fun _ => b) γ * c ^ (Sum.elim S.sig (fun _ => ∅) γ).card else 0)).trans ?_
  simp
  refine sum_congr rfl fun γ _ => ?_
  apply ite_congr <;> intros <;> rfl

lemma marked (c : ℝ) (j : Fin t) :
    (lift N S W b hw hb hdom).markedAt c j =
      ∑ γ, ∑ A : Finset (Fin t), if j ∈ A ∧ S.singles γ ⊆ A ∧ A ⊆ S.marks γ then
        W γ * c ^ (S.sig γ).card else 0 := by
  have hj (A : Finset (Fin t)) : ¬ (j ∈ A ∧ A = ∅) := by rintro ⟨h,rfl⟩; exact notMem_empty _ h
  refine (Fintype.sum_sum_type (fun γ : S.Γ ⊕ Fin N =>
    ∑ A : Finset (Fin t), if j ∈ A ∧ Sum.elim S.singles (fun _ => ∅) γ ⊆ A ∧
      A ⊆ Sum.elim S.marks (fun _ => ∅) γ then
        Sum.elim W (fun _ => b) γ * c ^ (Sum.elim S.sig (fun _ => ∅) γ).card else 0)).trans ?_
  simp [hj]
  refine sum_congr rfl fun γ _ => sum_congr rfl fun A _ => ?_
  apply ite_congr <;> intros <;> rfl

end Lift

/-- Replacement for P3b and P4 together. The first inequality prices only
realized configurations. It allows a factor common to the whole placement.
The remaining two estimates debit that factor once and use the same W. -/
def Estimate : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    let c := altCore.cperm hd ε h
    let E := scoreE hd Q ε h p x w η a
    ∃ (N : ℕ) (b : ℝ) (W : Comp hd Q ε h p x w → ℝ), 0 ≤ b ∧ (∀ γ, 0 ≤ W γ) ∧
      (∀ D k,
        ∑ i ∈ reqIdx hd Q ε h p x w D k,
          ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ *
            Real.exp (δK hd ε h * ((fp hd Q ε h p x w i).card : ℝ)) *
            2 ^ (dts hd Q ε h p x w i).card ≤
          (∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, W γ) * (1+b)^N) ∧
      (∑ γ, if singlesC hd Q ε h p x w γ = ∅ then
          W γ * c ^ (sigC hd Q ε h p x w γ).card else 0) + N * b ≤
        (D0.tolerance hd ε h).χ * E / 4 + Real.log (D0.base0 hd ε h) ∧
      ∑ j : Fin x.t, (∑ γ, ∑ A : Finset (Fin x.t),
        if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
          W γ * c ^ (sigC hd Q ε h p x w γ).card else 0) ^ 2 ≤
        (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * E

/-- The original pair of estimates is the case with no common payment. -/
theorem of_original (h3b : P3b) (h4 : P4) : Estimate := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine ⟨0, 0, WC hd Q ε h p x w η a u z v θ, le_rfl,
    WC_nonneg hd Q ε h p x w η a u z v θ, ?_, ?_,
    h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ⟩
  · intro D k
    rw [pow_zero, mul_one]
    obtain ⟨dec,hinj,hdec⟩ := p1b_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
        (fun ρ _ => prod_nonneg fun γ _ => WC_nonneg hd Q ε h p x w η a u z v θ γ))
    obtain ⟨-, hr, hf, he⟩ := hdec i hi
    exact term_le (dec i) (δK_pos hd ε h).le hr (fun _ => norm_nonneg _) hf he le_rfl
      (by positivity)
  · rw [mul_zero, add_zero]
    exact h3b hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

/-- Pay the common factor before passing to the marked component sums.
The predictor, the site price, and the target constant are unchanged. -/
theorem fineCoreInterior (h2 : P2) (h3a : P3a) (hpaid : Estimate) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
      (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3a hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  obtain ⟨N,b,W,hb,hW,hprice,hU,hM⟩ :=
    hpaid hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hbase := fineSys_dom hd Q ε h p x p1a_proof_cx p1b_proof_cx h2 hx ht hn hu hu'
    hz hz' hv hw hm hη a θ
  let S := sysOf hd Q ε h p x hbase
  have hdom (D k) : Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
      (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
        (∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, W γ) * (1+b)^N := by
    have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
    have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fp hd Q ε h p x w)
        (Fibre.raw hd Q ε h p x w η a u z v θ)
        (fun i => optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) := fun T =>
      p1a_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k T
    refine (cost_le_condCost hZ hA (δK hd ε h)).trans ((sum_le_sum fun i _ => ?_).trans
      (hprice D k))
    exact mul_le_mul_of_nonneg_left
      (h2 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ _)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨δK hd ε h, δK_pos hd ε h, lift N S W b hW hb hdom, ?_, ?_⟩
  · have hU' := (unmarked N S W b hW hb hdom (altCore.cperm hd ε h)).le.trans hU
    have hv' := add_le_add (hr w hw hm η hη a θ) hU'
    exact hv'.trans_eq (by dsimp only [scoreE]; ring)
  · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hM
    exact congrArg (fun x : ℝ => x^2) (marked N S W b hW hb hdom (altCore.cperm hd ε h) j)

end P4cx.Paid
end CritFPTAS.CA1V2J.P16.P16K
