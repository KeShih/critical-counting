import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_Truth_cx_Tail

/-!
# P16. Extracting large U4 terms from the signed square

The raw costs include the multiplier and the z power of each correction.
All gaps and all depths can be summed at each issuer. Above a cutoff
independent of the instance, the large issuers jointly cost at most
the already funded exponential, including the sum over their subsets.
The complementary menu has a deterministic bound with exponential
decay in both indices. The argument does not assign the entire load of
a stretch to its terminal.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Truth.Split
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2 SC.Phi SCProb
open P16K P16K3.NormCX altAgy.W2 altAgy.ShiftedN15 Witness Predict
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Two projections from the staged D0 definition. The Rev6 farm
takes these as hypotheses. -/
theorem shiftCaps (hm : D0.markLoss hd ≤ δcapSh hd)
    (hn : ⌈4 * Cg_sh hd / κ_sh hd⌉₊ + 1 ≤ D0.stopSlope hd) : Stop.ShiftCaps hd := by
  exact ⟨hm, (div_le_iff₀ (κ_sh_pos hd hm)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn)))⟩

local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
variable (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ) (i : Fin x.t) (g r : ℕ)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "b₀" => (Menus.scale hd ε h Q p x w η α)
local notation "c₀" => (Stop.inc x w i g r)
local notation "e₀" => (Stop.increment hd Q ε h p x w q₀ i g r)

def costed (z : ℂ) : ℂ := z ^ (1+r) * (D8.multiplier x w c₀ * e₀)

theorem row (I : IRec2 d) (hg : D5.stopGap I.base i.val = g)
    (y : Ω L₀ p x) (z v : ℂ) :
    z ^ (c₀).1.kappa * D8.row L₀ p x w y I c₀ v =
      costed hd Q ε h p x w y.1 i g r z := by
  have hk : (c₀).1.kappa = 1+r := by
    change 0 + 0 + (1+r) + 0 + 0 = 1+r
    omega
  rw [hk, Stop.row_eq hd Q ε h p x v w i g r I hg y]
  rfl

/-- A positive tilt remains even after the cost is evaluated at the
largest permitted z. -/
def tilt (z : ℂ) : ℝ :=
  Real.exp (s₀ / 8 * ((g:ℝ) + r)) * ‖costed hd Q ε h p x w η i g r z‖

def ratio : ℝ := Real.exp (-(s₀ / 4))
def pref : ℝ := Real.exp ν₀ * ((d:ℝ) - 1) / α

local notation "q" => (ratio hd ε)
local notation "D" => (pref hd ε h α)

lemma ratio_pos : 0 < q := Real.exp_pos _
include h in
lemma ratio_lt : q < 1 := Real.exp_lt_one_iff.mpr
  (neg_neg_of_pos (div_pos (D0.small_pos hd h) (by norm_num)))

lemma pref_pos (ha : 0 < α) : 0 < D := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) ha

variable (z : ℂ)
local notation "T₀" => (tilt hd Q ε h p x w η)

lemma tilt_nn : 0 ≤ T₀ i g r z :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma costed_le (hz : ‖z‖ ≤ Real.exp ν₀) :
    ‖costed hd Q ε h p x w η i g r z‖ ≤
      Real.exp ν₀ ^ (1+r) * (((d:ℝ)-1) * ‖e₀‖) := by
  unfold costed
  rw [norm_mul, norm_pow, norm_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (mul_le_mul_of_nonneg_right (Envelope.multiplier_norm_le hd x w c₀) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)

theorem tilt_le (ha : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t+1) (hz : ‖z‖ ≤ Real.exp ν₀) :
    T₀ i g r z ≤ D * b₀ i * q ^ g * q ^ r := by
  have hb := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η α i)
  have he := (div_le_iff₀ hb).mp
    (Stop.normalized_level hd Q ε h p x w q₀ i g r s₀ α ha hg ν₀)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let K := Real.exp (s₀ / 8 * ((g:ℝ) + r)) * (Real.exp ν₀ * ((d:ℝ)-1))
  have hk : 0 ≤ K := by unfold K; have : 0 ≤ (d:ℝ)-1 := by linarith
                        positivity
  refine (mul_le_mul_of_nonneg_left (costed_le hd Q ε h p x w η i g r z hz)
    (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hk).trans ?_)
  · rw [pow_add, pow_one, ← Real.exp_nat_mul, mul_comm (r:ℝ)]
    unfold K
    exact le_of_eq (by ring)
  have hs := D0.small_pos hd h
  have ht : Real.exp (s₀ / 8 * ((g:ℝ) + r)) *
      (Real.exp (-(s₀ * g / 2)) * Real.exp (ν₀ - s₀ / 2) ^ r) ≤ q ^ g * q ^ r := by
    unfold ratio
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (altAgy.tube_le_small_div_16 hd ε h)
      (Nat.cast_nonneg (α := ℝ) r),mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) g)]
  rw [mul_assoc (D * b₀ i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (pref_pos hd ε h α ha).le hb.le))
  unfold K pref
  exact le_of_eq (by ring)


/-- The actual length of the list of correction alternatives in D4.stopped. -/
def count (x : Instc d) (w : Word d x.t) (i : Fin x.t) :=
  D4.depth x w i.val (slotL (letterAt w i))

variable (M : ℕ)
def tail : ℝ :=
  ∑ k ∈ Icc 1 (x.t+1), ∑ n ∈ Ico M (count x w i), T₀ i k n z

local notation "H" => (tail hd Q ε h p x w η)
local notation "G" => ((1-q)⁻¹)

lemma tail_nn : 0 ≤ H i z M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => tilt_nn ..

theorem tail_le (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀) :
    H i z M ≤ q ^ M * (D * G * G) * b₀ i := by
  have hq := ratio_pos hd ε
  have ht := ratio_lt hd ε h
  have hb := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η α i)
  have hD := pref_pos hd ε h α ha
  have hj : ∑ n ∈ Ico M (count x w i), q ^ n ≤ q ^ M * G := by
    rw [← div_eq_mul_inv]
    exact geom_sum_Ico_le_of_lt_one hq.le ht
  have hg : ∑ k ∈ Icc 1 (x.t+1), q ^ k ≤ G := by
    refine le_trans ?_ (altAgy.geom_sum_le_inv hq.le ht (x.t+2))
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
      (fun _ _ _ => pow_nonneg hq.le _)
  refine (sum_le_sum fun k hk => sum_le_sum fun n _ =>
    tilt_le hd Q ε h p x w η α i k n z ha (mem_Icc.mp hk) hz).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [← sum_mul, ← Finset.mul_sum]
  have h0 := sub_pos.mpr ht
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hj
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  ring

/-- A numerical allowance per selected site, with the empty choice
retaining weight one. -/
def ticket (b : ℝ) := if 2 ≤ b then b - 1 else 0

lemma ticket_nn (b : ℝ) : 0 ≤ ticket b := by
  unfold ticket
  split <;> linarith

lemma one_add_ticket {b : ℝ} (hb : 1 ≤ b) : 1 + ticket b ≤ b := by
  unfold ticket
  split <;> linarith

def Cut (c : ℝ) : Prop := q ^ M * (D * G * G) ≤ c / 2

theorem cut_exists (ha : 0 < α) {c : ℝ} (hc : 0 < c) :
    ∃ M, Cut hd ε h α M c := by
  have ht := ratio_lt hd ε h
  have hD := pref_pos hd ε h α ha
  have h0 : 0 < G := inv_pos.mpr (sub_pos.mpr ht)
  have hy : 0 < D * G * G := by positivity
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hc) hy) ht
  exact ⟨N, ((lt_div_iff₀ hy).mp hN).le⟩

def extracted : ℝ := if 2 ≤ b₀ i then H i z M else 0
local notation "X" => (extracted hd Q ε h p x w η α)
variable {c : ℝ}

lemma extracted_nn : 0 ≤ X i z M := by
  unfold extracted
  split
  · exact tail_nn ..
  exact le_rfl

theorem extract_le (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀)
    (hc : 0 < c) (hm : Cut hd ε h α M c) :
    X i z M ≤ c * ticket (b₀ i) := by
  unfold extracted ticket
  split
  · have hb := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η α i)
    refine (tail_le hd Q ε h p x w η α i z M ha hz).trans
      ((mul_le_mul_of_nonneg_right hm hb.le).trans ?_)
    nlinarith
  simp

theorem left_le (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀)
    (hc : 0 < c) (hm : Cut hd ε h α M c) :
    H i z M - X i z M ≤ c := by
  unfold extracted
  split
  · simpa using hc.le
  have hb := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η α i)
  rw [sub_zero]
  refine (tail_le hd Q ε h p x w η α i z M ha hz).trans
    ((mul_le_mul_of_nonneg_right hm hb.le).trans ?_)
  nlinarith


/-- The low menu bound only depends on the fixed constants and cutoff. -/
def low : ℝ :=
  ((d:ℝ)-1) * (2 * |D0.proj5 hd ε|) * Real.exp ((ν₀ + s₀/8) * (1 + (M:ℝ)))

local notation "K" => (low hd ε h M)

lemma low_nn : 0 ≤ K := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ (d:ℝ)-1 := by linarith
  unfold low
  positivity

theorem low_le (hr : r < M) (hz : ‖z‖ ≤ Real.exp ν₀) :
    T₀ i g r z ≤ K * q^g := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ)-1 := by linarith
  have he : D0.early hd ε ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hv : s₀ ≤ Real.log d / 64 := (D0.small_le_early hd h).trans he
  have hh : (r:ℝ) ≤ M := by exact_mod_cast hr.le
  have hl : Real.exp (s₀ / 8 * ((g:ℝ) + r)) *
      (Real.exp ν₀ ^ (1+r) * Real.exp ((-Real.log d + D0.early hd ε) * g)) ≤
      Real.exp ((ν₀ + s₀ / 8) * (1 + (M:ℝ))) * q ^ g := by
    unfold ratio
    simp only [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hg : (0:ℝ) ≤ g := Nat.cast_nonneg _
    have hs := D0.small_pos hd h
    linarith only [hs,mul_le_mul_of_nonneg_left hh hs.le,
      mul_le_mul_of_nonneg_left hh (D0.tube_pos hd ε h).le,
      mul_le_mul_of_nonneg_right hv hg, mul_le_mul_of_nonneg_right he hg,
      mul_nonneg (ConcreteCA1.L.log_pos_of_two_le hd).le hg]
  have hi := Stop.increment_le hd Q ε h p x w q₀ i g r
  refine (mul_le_mul_of_nonneg_left ((costed_le hd Q ε h p x w η i g r z hz).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hd0) (by positivity)))
    (Real.exp_pos _).le).trans ?_
  unfold low
  rw [mul_assoc (((d:ℝ)-1) * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by ring)

/-- Payment for one site only when its high alternatives occur. -/
def divisor (b : ℝ) := max 1 (ticket b)

lemma divisor_ge (b : ℝ) : 1 ≤ divisor b := le_max_left _ _

def residual (b : ℝ) (M r : ℕ) := if M ≤ r then divisor b else 1

/-- Every gap and depth, including all alternatives in D4.stopped.
Only the high alternatives are divided by a site price. -/
theorem menu_high (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀)
    (hc : 0 < c) (hm : Cut hd ε h α M c) :
    ∑ k ∈ Icc 1 (x.t+1), ∑ n ∈ Ico M (count x w i),
      T₀ i k n z / residual (b₀ i) M n ≤ c := by
  have he : (∑ k ∈ Icc 1 (x.t+1), ∑ n ∈ Ico M (count x w i),
      T₀ i k n z / residual (b₀ i) M n) = H i z M / divisor (b₀ i) := by
    unfold tail
    simp only [Finset.sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun n hn => by
      rw [residual,if_pos (mem_Ico.mp hn).1]
  rw [he, div_le_iff₀ (zero_lt_one.trans_le (divisor_ge _))]
  by_cases hh : 2 ≤ b₀ i
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le)
    simpa only [extracted, if_pos hh] using
      extract_le hd Q ε h p x w η α i z M ha hz hc hm
  refine le_trans ?_ (le_mul_of_one_le_right hc.le (divisor_ge _))
  simpa only [extracted, if_neg hh, sub_zero] using
    left_le hd Q ε h p x w η α i z M ha hz hc hm

theorem menu_low (hz : ‖z‖ ≤ Real.exp ν₀) :
    ∑ k ∈ Icc 1 (x.t+1), ∑ n ∈ range (min M (count x w i)), T₀ i k n z ≤
      (M:ℝ) * K * G := by
  have hq := ratio_pos hd ε
  have hK := low_nn hd ε h M
  have hg : ∑ k ∈ Icc 1 (x.t+1), q ^ k ≤ G := by
    refine le_trans ?_ (altAgy.geom_sum_le_inv hq.le (ratio_lt hd ε h) (x.t+2))
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
      (fun _ _ _ => pow_nonneg hq.le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine (sum_le_sum fun n hn => low_le hd Q ε h p x w η i k n z M
    (lt_of_lt_of_le (mem_range.mp hn) (min_le_left _ _)) hz).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)

theorem menu_all (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀)
    (hc : 0 < c) (hm : Cut hd ε h α M c) :
    ∑ k ∈ Icc 1 (x.t+1), ∑ n ∈ range (count x w i),
      T₀ i k n z / residual (b₀ i) M n ≤ (M:ℝ) * K * G + c := by
  refine le_trans ?_ (add_le_add (menu_low hd Q ε h p x w η i z M hz)
    (menu_high hd Q ε h p x w η α i z M ha hz hc hm))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have he : Ico M (count x w i) = Ico (min M (count x w i)) (count x w i) := by
    ext n
    simp only [mem_Ico]
    omega
  rw [he, ← sum_range_add_sum_Ico _ (min_le_right M (count x w i))]
  refine le_of_eq (congrArg (· + _) (sum_congr rfl fun n hn => ?_))
  have hn' := lt_of_lt_of_le (mem_range.mp hn) (min_le_left _ _)
  rw [residual, if_neg (not_le.mpr hn'), div_one]

variable (a : D7.Cover (plan hd Q ε h) p x)
  (f : Units hd Q ε h p x)
local notation "E" => (KBDTol.χ τ₀ * scoreEOf hd Q ε h p x f w η a)

def allowance (J : Finset (Fin x.t)) : ℝ := ∏ j ∈ J, ticket (b₀ j)
local notation "A" => (allowance hd Q ε h p x w η α)

lemma allowance_nn (J : Finset (Fin x.t)) : 0 ≤ A J :=
  prod_nonneg fun _ _ => ticket_nn _

theorem sum_allowance : ∑ J, A J ≤ ∏ j, b₀ j := by
  unfold allowance
  rw [← powerset_univ, ← prod_one_add]
  exact prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (ticket_nn _))
    (fun j _ => one_add_ticket (Menus.scale_ge hd ε h Q p x w η α j))

theorem sum_allowance_sq (hb : Menus.Budget hd ε h Q p x α f)
    (hw : (x.P.bareRun w).isSome) (hs : altAgy.SampleGood hd Q ε h p x η) :
    (∑ J, A J)^2 ≤ Real.exp (E / 8) := by
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => allowance_nn ..)
    (sum_allowance hd Q ε h p x w η α) 2).trans ?_
  rw [← prod_pow]
  exact Menus.bill_of_sum hd ε h Q p x w η α (hb w hw η hs a)

/-- Raw positive sum over *all* sets of issuing times, all gaps, and
all deep correction levels at those times. Arbitrary fixed per-link
overhead 1/c is absorbed before the graph is chosen. -/
theorem unrestricted (ha : 0 < α) (hz : ‖z‖ ≤ Real.exp ν₀)
    (hc : 0 < c) (hm : Cut hd ε h α M c)
    (hb : Menus.Budget hd ε h Q p x α f)
    (hw : (x.P.bareRun w).isSome) (hs : altAgy.SampleGood hd Q ε h p x η) :
    (∑ J : Finset (Fin x.t), ∏ j ∈ J, X j z M / c)^2 ≤ Real.exp (E / 8) := by
  refine le_trans ?_ (sum_allowance_sq hd Q ε h p x w η α a f hb hw hs)
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    div_nonneg (extracted_nn ..) hc.le) (sum_le_sum fun J _ => ?_) 2
  refine prod_le_prod₀ (fun _ _ => div_nonneg (extracted_nn ..) hc.le) fun j _ => ?_
  rw [div_le_iff₀ hc,mul_comm]
  exact extract_le hd Q ε h p x w η α j z M ha hz hc hm


/-! ## A partition of the original signed sum

The class of an occurrence records only the positions using extracted
levels. Neither the depth nor the priority centering choice is fixed.
In particular the two terminal variants of a stretch are still summed
together before taking the norm. -/

local notation "cs₁" => (D8.placements L₀ p x w)
local notation "Idx" => (Fin (List.length cs₁))

def selected (l : Idx) : Finset (Fin x.t) :=
  univ.filter fun j => 2 ≤ b₀ j ∧ ∃ g r, M ≤ r ∧
    ∃ I, (I, Stop.inc x w j g r) ∈ P7.ordered x ((cs₁).get l) ∧
      D5.stopGap I.base j.val = g

local notation "U" => (selected hd Q ε h p x w η α M)

theorem charged (l : Idx) (j : Fin x.t) (hj : j ∈ U l) :
    1 ≤ ticket (b₀ j) := by
  have hh := (mem_filter.mp hj).2.1
  rw [ticket,if_pos hh]
  linarith

theorem allowance_pos (l : Idx) : 0 < A (U l) :=
  prod_pos fun j hj => zero_lt_one.trans_le (charged hd Q ε h p x w η α M l j hj)

variable (u : U3) (v : ℂ)
local notation "C₁" => (P16.core hd Q ε h p x η a u z v w)

def restricted (J : Finset (Fin x.t)) (y : Word d x.t) : ℂ :=
  ∑ l ∈ univ.filter (fun l => U l = J),
    C₁ l * (factor Q L₀ p y ((cs₁).get l) : ℂ) / (A (U l) : ℂ)

local notation "R" => (restricted hd Q ε h p x w η α z M a u v)

/-- This retains the cross terms within each class, with no positivity
assumption on a D8 coefficient. -/
theorem partition (y : Word d x.t) (hy : move x.P w y ≠ 0) :
    fibre hd Q ε h p x η a u z v y = ∑ J, (A J : ℂ) * R J y := by
  rw [fibre_eq hd Q ε h p x η a u z v w hy]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := U) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun J _ => ?_
  unfold restricted
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← (mem_filter.mp hl).2]
  have ha := Complex.ofReal_ne_zero.mpr (allowance_pos hd Q ε h p x w η α M l).ne'
  exact (mul_div_cancel₀ _ ha).symm.trans (by ring)

theorem weighted_square {ι : Type} [Fintype ι] (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (F : ι → ℂ) :
    ‖∑ j, (b j : ℂ) * F j‖^2 ≤ (∑ j, b j) * ∑ j, b j * ‖F j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ fun j => (b j : ℂ) * F j) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hb i)
    (fun i _ => mul_nonneg (hb i) (sq_nonneg _)) ?_
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb j)]
  exact le_of_eq (by ring)

def second :=
  ∑ J, A J * ∑ y, move x.P w y * ‖R J y‖^2

theorem average :
    ∑ y, move x.P w y * ‖fibre hd Q ε h p x η a u z v y‖^2 ≤
      (∑ J, A J) * second hd Q ε h p x w η α z M a u v := by
  unfold second
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Finset (Fin x.t))))]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : move x.P w y = 0
  · simp [hy]
  rw [partition hd Q ε h p x w η α z M a u v y hy]
  refine (mul_le_mul_of_nonneg_left
    (weighted_square A (allowance_nn hd Q ε h p x w η α) (fun J => R J y))
    (move_nn x w y)).trans_eq ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun J _ => by ring

local notation "B₀" => (D0.base0 hd ε h)
local notation "H₁" => (D6.Sample L₀ p x)
local notation "A₁" => (D7.Cover L₀ p x)
variable (policy : Input hd Q ε h p x)

/-- A sufficient averaged estimate. The same predictor is used for
every subset of large issuers. -/
def Test (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₁, altAgy.SampleGood hd Q ε h p x η →
    ∀ a : A₁,
    let B := ∑ t, wt (permBare x.P w) B₀ (τ₀).ρ t
    let l := linear (play hd Q ε h p x f policy (Score.view hd Q ε h p x η) a u z v) w
    let e := (τ₀).χ * scoreEOf hd Q ε h p x f w η a
    second hd Q ε h p x w η α z M a u v ≤
      (∑ J, allowance hd Q ε h p x w η α J) *
        (B^2 * (2 * Real.exp (2 * l + 15 * e / 8)))

private theorem absorb {b r l e B : ℝ} (hb : b^2 ≤ Real.exp (e/8)) (hn : 0 ≤ b)
    (hr : r ≤ b * (B^2 * (2 * Real.exp (2 * l + 15 * e / 8)))) :
    b * r ≤ B^2 * (2 * Real.exp (2*l + 2*e)) := by
  refine (mul_le_mul_of_nonneg_left hr hn).trans ?_
  rw [← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  rw [show 2*l + 2*e = e/8 + (2*l + 15*e/8) by ring, Real.exp_add (e/8)]
  ring

theorem aggregate (u : U3) (z v : ℂ)
    (hb : Menus.Budget hd ε h Q p x α f)
    (ht : Test hd Q ε h p x α M f policy u z v) :
    Aggregate hd Q ε h p x (altAgy.SampleGood hd Q ε h p x) f policy u z v := by
  intro w hw hm η hy a
  have he := sum_allowance_sq hd Q ε h p x w η α a f hb (x.P.sdl_bareLive_of_live w hw) hy
  refine (average hd Q ε h p x w η α z M a u v).trans ?_
  refine (absorb he (sum_nonneg fun _ _ => allowance_nn ..) (ht w hw hm η hy a)).trans_eq ?_
  rw [← mul_assoc 2 (τ₀).χ]
  rfl


/-- Pointwise version for a fixed row, including the cost power. The
depth need not lie in the available menu. -/
theorem marked_level (ha : 0 < α) (hg : 1 ≤ g ∧ g ≤ x.t+1)
    (hc : 0 < c) (hm : Cut hd ε h α M c) (hr : M ≤ r)
    (I : IRec2 d) (hi : D5.stopGap I.base i.val = g) (s : Bool) :
    Real.exp ν₀ ^ (c₀).1.kappa * ‖altAgy.unitFixedRow L₀ p x w hd η (I,c₀)‖ *
      |Signs.bit (b₀ i) s| ≤ c := by
  let z' : ℂ := (Real.exp ν₀ : ℂ)
  have hz : ‖z'‖ = Real.exp ν₀ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hk : (c₀).1.kappa = 1+r := by
    change 0 + 0 + (1+r) + 0 + 0 = 1+r
    omega
  have hb := zero_lt_one.trans_le (Menus.scale_ge hd ε h Q p x w η α i)
  have hbit : |Signs.bit (b₀ i) s| = (b₀ i)⁻¹ := by
    cases s <;> simp [Signs.bit,abs_of_pos hb]
  rw [hk,Stop.fixed_eq hd Q ε h p x w η i g r I hi,hbit,← div_eq_mul_inv,
    div_le_iff₀ hb,← hz,← norm_pow,← norm_mul]
  have hq := ratio_pos hd ε
  have ht := ratio_lt hd ε h
  have hD := pref_pos hd ε h α ha
  have hG : 1 ≤ G := (one_le_inv₀ (sub_pos.mpr ht)).mpr (by linarith)
  have hc' : q ^ M * D ≤ c := by
    have hh := le_mul_of_one_le_right hD.le hG
    exact (mul_le_mul_of_nonneg_left (hh.trans
      (le_mul_of_one_le_right (hD.le.trans hh) hG)) (pow_nonneg hq.le M)).trans
      (le_trans hm (half_le_self hc.le))
  refine le_trans ?_ ((tilt_le hd Q ε h p x w η α i g r z' ha hg hz.le).trans ?_)
  · exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (div_nonneg (D0.small_pos hd h).le (by norm_num))
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  have hh := mul_le_mul (pow_le_one₀ hq.le ht.le (n := g))
    (pow_le_pow_of_le_one hq.le ht.le hr) (pow_nonneg hq.le r) zero_le_one
  rw [one_mul] at hh
  calc
    _ = (q ^ g * q ^ r) * D * b₀ i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hh hD.le).trans hc') hb.le

def Interior (β : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ r : Input hd Q ε h p x, Test hd Q ε h p x α M
      (enriched hd Q ε h p x (Stop.reserve hd Q ε h p x β α)) r u z v

/-- One fixed cutoff for all inputs, with an arbitrarily small
allowance on the deep menu. -/
theorem kbdGoal_of_split
    (hs : ∀ {d : ℕ} (hd : 2 ≤ d), Stop.ShiftCaps hd)
    (hr : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (β α : ℝ), Stop.Funding hd Q ε h β α → ∃ c : ℝ, 0 < c ∧
      ∀ M, Cut hd ε h α M c → ∀ (p : Par) (x : Instc d),
      OK (plan hd Q ε h).K ε p x → Interior hd Q ε h p x α M β) :
    P16.KbdGoal := by
  apply kbdGoal_of_moment
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨β,α,hf⟩ := Stop.funding_exists hd Q ε h (hs hd)
  obtain ⟨c,hc,htest⟩ := hr hd Q ε h β α hf
  obtain ⟨M,hM⟩ := cut_exists hd ε h α hf.2.1.1 hc
  obtain ⟨r,hr⟩ := htest M hM p x hx ht hn hm u hu hu' z hz hz' v hv
  have ht' : 1 ≤ x.t := by omega
  have hb := Menus.funded hd ε h Q p x α β (hs hd) hf ht'
  exact ⟨_,_,altAgy.sampleLaw_sampleGood_ae hd Q ε h p x,
    moment_of_aggregate hd Q ε h p x _ _ r (enriched_nn hd Q ε h p x _)
      (enriched_paid hd Q ε h p x _ ht') u z v
      (aggregate hd Q ε h p x α M _ r u z v hb hr)⟩

end CritFPTAS.CA1V2J.P16.Truth.Split

namespace CritFPTAS.CA1V2J.P16.Truth.Integrated
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2 SC.Phi SCProb
open P16K altAgy.W2 Witness Predict
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## An integrated comparison in the actual squared norm

The comparison uses the B26 score and predictable policy with the
original constants. An upper estimate after the hidden integral suffices.
It need not hold separately for every spin or cover.
-/

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => (D0.layout hd ε)
local notation "B₀" => (D0.base0 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "μ₀" => (D7.sampleLaw L₀ p x)
local notation "ext₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t

variable (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
  (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
local notation "D" => (data hd Q ε h p x f r hf hp)
local notation "E₀" => (scoreEOf hd Q ε h p x f)

def priceSum (w : Word d x.t) := ∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s

lemma priceSum_ge (w : Word d x.t) : 1 ≤ priceSum hd ε h x w := by
  let P := permBare x.P w
  let s : Sig P := ⟨∅,mem_powerset.mpr (empty_subset P)⟩
  have hB := D0.base0_ge hd ε h
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  refine le_trans ?_ (single_le_sum (fun i _ =>
    (price P (zero_lt_one.trans_le hB) hr i).le) (mem_univ s))
  simpa [Witness.wt,s] using hB

def exponent (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) :=
  linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w +
    (τ₀).χ * E₀ w η a

def amplitude (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) :=
  priceSum hd ε h x w * Real.exp (exponent hd Q ε h p x f r w η a u z v)

local notation "b₀" => (amplitude hd Q ε h p x f r)

def majorant (w : Word d x.t) (u : U3) (z v : ℂ) :=
  ∫ η, ∑ a, a₀ a * b₀ w η a u z v ∂μ₀

local notation "M₀" => (majorant hd Q ε h p x f r)

def atView (w : Word d x.t) (a : A₀) (u : U3) (z v : ℂ)
    (q : Score.View hd Q ε h p x) : ℝ :=
  priceSum hd ε h x w * Real.exp (linear (play hd Q ε h p x f r q a u z v) w +
    (τ₀).χ * (f w a q + C₀ * (1 + SCB26.rObs x.P x.t w)))

lemma amplitude_bm (w : Word d x.t) (a : A₀) (u : U3) (z v : ℂ) :
    P8.BM (fun η => (b₀ w η a u z v : ℂ)) :=
  P8.BM.of_fintype (fun q => (atView hd Q ε h p x f r w a u z v q : ℂ))
    (Score.view_meas hd Q ε h p x)

lemma majorant_integrable (w : Word d x.t) (u : U3) (z v : ℂ) :
    Integrable (fun η => ∑ a, a₀ a * b₀ w η a u z v) μ₀ :=
  Score.view_integrable hd Q ε h p x
    (fun q => ∑ a, a₀ a * atView hd Q ε h p x f r w a u z v q)

def comparison :
    PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := μ₀
  probH0 := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (grid_ok hd Q ε h p x)
  Phi := fun w _ u z v => (ext₀ w : ℂ) * (M₀ w u z v : ℂ)
  Zdirect := fun w _ η a u z v => (b₀ w η a u z v : ℂ)
  phi_eq := by
    intro w _ u z v
    unfold majorant SC.KID.extFull
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  Zdirect_int := by
    have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
    intro w _ u z v
    have hb (a : A₀) := amplitude_bm hd Q ε h p x f r w a u z v
    exact ⟨integrable_finsetSum _ fun a _ => (hb a).integrable.const_mul _,
      integrable_finsetSum _ fun a _ => (bm_norm_sq (hb a)).const_mul _⟩
  score := E₀
  score_ge_one := (carrier hd Q ε h p x D).score_ge_one
  lpred := (D).lp
  b29_int := (D).exp_int

local notation "Φ" => (comparison hd Q ε h p x f r hf hp)

theorem point (u : U3) (z v : ℂ) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T Φ u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  classical
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _
      (variation_paid hd Q ε h p x f r hf hp u z v w ⟨hb,hm⟩ η a)
  intro w η a hb hm
  let e := exponent hd Q ε h p x f r w η a u z v
  let b : Sig (permBare x.P w) → ℂ := fun _ => (Real.exp e : ℂ)
  have he (ρ : Fin x.t → Fin m) : (Φ).Zdirect w ρ η a u z v =
      ∑ s, (wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * b s := by
    unfold b
    rw [← sum_mul,← Complex.ofReal_sum,← Complex.ofReal_mul]
    rfl
  have hb' (s : Sig (permBare x.P w)) : ‖b s‖^2 ≤ 2 * Real.exp
      (2 * linear ((D).lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a) := by
    rw [show 2 * linear ((D).lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a = e+e by
      unfold e exponent
      change 2 * linear (play hd Q ε h p x f r _ _ _ _ _) w + _ = _
      ring]
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.exp_add, ← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have hE := scoreB26_ge_one K₀ x.P X₀ (D).eu (D).nonneg (obstacle_ge hd ε) w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ (D).nonneg (obstacle_ge hd ε) w η a)
  have hχ : 0 < (τ₀).χ' := (D0.kbdSpec hd ε h).2.2.1
  have hχ' : (τ₀).χ' ≤ 1/2 := (D0.kbdSpec hd ε h).2.2.2.1
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hw : 1 ≤ D0.padding hd ε := by unfold D0.padding; omega
  let P := permBare x.P w
  let k := fun s : Sig P => s.val.card
  refine ⟨E₀ w η a,Sig P,inferInstance,fun s => contracted d m x.t (b s),
    wt P B₀ (τ₀).ρ,k,k,fun _ => 0,zero_le_one.trans hE,le_rfl,hπ,
    fun s => (price P hB hr s).le,?_,fun s => edge _,?_,?_,?_,strat _ _ _ hw hB.le hr.le⟩
  · intro ρ
    exact (he ρ).trans (sum_congr rfl fun s _ => congrArg (_ * ·) (Witness.eval _ ρ).symm)
  · exact fun s => p4 Q w (b s) (hb' s)
  · exact fun s => ⟨ties (b s) (half_pos hχ) (by linarith only [hχ']) hE,
      mul_nonneg (by positivity) (zero_le_one.trans hE)⟩
  · exact fun s => (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hw)

include hf hp in
theorem bound (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    ∑ w, pathWt hd x.P x.Dr p.rb p.bexp x.n x.T w * (M₀ w u z v)^2 ≤ limitSq hd Q ε h x := by
  classical
  have hpt := point hd Q ε h p x f r hf hp u z v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => (Φ).Phi w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v,rfl,?_,fun y _ r _ s _ =>
        fixed_point Φ u z v hpt y r s⟩ u hu z hz v hv)
  · simp only [comparison]
    unfold pathWt
    rw [← sum_mul,← Complex.ofReal_sum,postW_sum Q hd,Complex.ofReal_one,one_mul,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs,mul_assoc]
  · -- Apply B26 on the induced problem and transport the walk to x.P.
    have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
    have hk := grid_ok hd Q ε h p x
    have hB := h26 x.n x.T x.t hn K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _)
      a₀ (fun _ => measureReal_nonneg) (cover_sum L₀ p x hk).le (D).eu
      (fun w _ => (D).nonneg w)
      (fun w hw τ a => by
        rw [D7.bareRun_PS] at hw
        rw [D7.zWord_PS, D7.biasBare_PS]
        exact (D).moment w hw τ a) (D).meas
    unfold SCB26.B26IntIface at hB ⊢
    simp only [D7.bareE_PS, D7.rObs_PS] at hB
    exact hB


local notation "pw₀" => (pathWt hd x.P x.Dr p.rb p.bexp x.n x.T)

theorem amplitude_nn (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) :
    0 ≤ b₀ w η a u z v :=
  mul_nonneg (zero_le_one.trans (priceSum_ge hd ε h x w)) (Real.exp_pos _).le

theorem majorant_nn (w : Word d x.t) (u : U3) (z v : ℂ) : 0 ≤ M₀ w u z v :=
  integral_nonneg fun η => sum_nonneg fun a _ =>
    mul_nonneg measureReal_nonneg (amplitude_nn hd Q ε h p x f r w η a u z v)

/-- The only remaining inequality can be imposed after taking the
hidden average of each placement, retaining the cross terms on
each support. -/
def Test (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    RevealBound (integratedCharge hd Q ε h p x u z v w) ((M₀ w u z v)^2)

include hf hp in
theorem square_of_test (hx : OK (L₀).K ε p x)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (hh : Test hd Q ε h p x f r u z v) :
    SquareBound hd Q ε h p x u z v := by
  unfold SquareBound
  rw [square_eq hd Q ε h p x u z v hx hv]
  refine le_trans (sum_le_sum fun w _ => ?_) (bound hd Q ε h p x f r hf hp hx hu hz hv)
  by_cases hw : x.P.live w
  · by_cases hm : maskBare x.P x.n x.T w = 0
    · simp [pathWt,SC.KID.extFull,maskV_eq_maskBare_of_live _ _ _ _ hw,hm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (liveMass_nonneg _ _) (sq_nonneg _))
    rw [localSquare_support]
    exact (reveal_iff _ (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (move_nn x w _) (sq_nonneg _)) (sq_nonneg _)).mp (hh w hw hm)
  have h0 : liveMass (x.P.toTree hd) w = 0 :=
    if_neg (show ¬ (x.P.toTree hd).live w from hw)
  simp [pathWt,h0]

def Interior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (g : Units hd Q ε h p x) (l : Input hd Q ε h p x),
      Nonneg hd Q ε h p x g ∧ Paid hd Q ε h p x g ∧ Test hd Q ε h p x g l u z v

theorem kbdGoal_of_integrated
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → Interior hd Q ε h p x) :
    P16.KbdGoal := by
  apply kbdGoal_iff_reveal.mpr
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨g,l,hg,hl,he⟩ := hs hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  exact (reveal_iff_square hd Q ε h p x hx u z v hv).mpr
    (square_of_test hd Q ε h p x g l hg hl hx hu' hz' hv he)

variable (w : Word d x.t) (u : U3) (z v : ℂ)
local notation "cs₀" => (D8.placements L₀ p x w)
local notation "Idx" => (Fin (List.length cs₀))

theorem coeff_le (i : Idx) (R : ℝ)
    (hr : ∀ η : H₀, altAgy.SampleGood hd Q ε h p x η → ∀ a : A₀,
      ‖P16.core hd Q ε h p x η a u z v w i‖ ≤ R * b₀ w η a u z v) :
    ‖coeffAt hd Q ε h p x u z v w i‖ ≤ R * M₀ w u z v := by
  have hk := grid_ok hd Q ε h p x
  have := D7.sampleLaw_prob L₀ p x hd hk
  have hb := product_bm hd Q ε h p x u z v w ((cs₀).get i)
  have hi : Integrable (fun η => ∑ a, (a₀ a : ℂ) * P16.core hd Q ε h p x η a u z v w i) μ₀ :=
    integrable_finsetSum _ fun a _ => (direct_bm L₀ p x hb a).integrable.const_mul _
  unfold coeffAt coefficient majorant
  rw [direct_integral L₀ p x hd hk hb, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm
    ((majorant_integrable hd Q ε h p x f r w u z v).const_mul R) ?_)
  filter_upwards [altAgy.sampleLaw_sampleGood_ae hd Q ε h p x] with η hy
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ a₀ a from measureReal_nonneg),mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hr η hy a) measureReal_nonneg

include hf in
theorem null_ge (η : H₀) (a : A₀) :
    Real.exp ((τ₀).χ * E₀ w η a / 8) ≤
      amplitude hd Q ε h p x f 0 w η a u z v := by
  have he : 0 ≤ E₀ w η a :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ a => hf b a _)
      (obstacle_ge hd ε) w η a)
  have hh : play hd Q ε h p x f 0 (Score.view hd Q ε h p x η) a u z v = 0 := by
    funext l
    simp [play,Predict.guard]
  unfold amplitude exponent
  rw [hh,show linear (0 : Policy d) w = 0 by simp [altAgy.linear_eq_sum_slotMul],zero_add]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (priceSum_ge hd ε h x w))
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg (D0.tolerance_pos hd ε h).1.le he])

include hf in
theorem coeff_marked (hw : x.P.live w) (α : ℝ) (hb : Menus.Budget hd ε h Q p x α f)
    (i : Idx) {R : ℝ} (hR : 0 ≤ R) (U : Finset (Fin x.t))
    (hr : ∀ η : H₀, altAgy.SampleGood hd Q ε h p x η → ∀ (a : A₀) (s : Fin x.t → Bool),
      ‖P16.core hd Q ε h p x η a u z v w i *
        (Signs.mark (Menus.scale hd ε h Q p x w η α) U s : ℂ)‖ ≤ R) :
    ‖coeffAt hd Q ε h p x u z v w i‖ ≤ R * majorant hd Q ε h p x f 0 w u z v := by
  apply coeff_le
  intro η hy a
  let b := Menus.scale hd ε h Q p x w η α
  let c := P16.core hd Q ε h p x η a u z v w i
  have hb' : ∀ j, 1 ≤ b j := Menus.scale_ge hd ε h Q p x w η α
  have hbill := Menus.bill_of_sum hd ε h Q p x w η α
    (hb w (x.P.sdl_bareLive_of_live w hw) η hy a)
  have he := Signs.restore b (fun _ : Unit => U) hb' (fun _ => c)
  simp only [Fintype.sum_unique] at he
  have hc : ‖c‖ ^ 2 ≤ Signs.bill b * R^2 := by
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => sq_nonneg _))
    refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hr η hy a s) 2) (Signs.law_nn b hb' s)).trans_eq ?_
    rw [← sum_mul,Signs.law_sum,one_mul]
  have h1 := null_ge hd Q ε h p x f hf w u z v η a
  have h2 : 1 ≤ Signs.bill b := one_le_prod₀ fun j _ => one_le_pow₀ (hb' j)
  have ha := h2.trans (hbill.trans h1)
  apply le_of_sq_le_sq _ (mul_nonneg hR (zero_le_one.trans ha))
  rw [mul_pow,mul_comm (R^2)]
  exact hc.trans (mul_le_mul_of_nonneg_right
    ((hbill.trans h1).trans (le_self_pow₀ ha (by decide : (2 : ℕ) ≠ 0))) (sq_nonneg _))


section Cross
open scoped ComplexConjugate

/-- No independence of the remaining placements from the shared
rank is required. The norm is taken after the hidden integral. -/
theorem cross_le {ι : Type} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (a : ι → ℝ) (C : ℂ) (R : ι → ℂ) :
    |∑ i, π i * (2 * a i * (C * conj (R i)).re)| ≤
      2 * Real.sqrt (∑ i, π i * a i^2) * ‖C‖ * rms π R := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => Real.sqrt (π i) * |a i|) (fun i => Real.sqrt (π i) * ‖R i‖)
  simp only [mul_pow, sq_abs, Real.sq_sqrt (hπ _)] at hs
  rw [show 2 * Real.sqrt (∑ i, π i * a i^2) * ‖C‖ * rms π R =
      2 * ‖C‖ * (Real.sqrt (∑ i, π i * a i^2) * rms π R) by ring]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ‖C‖)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hπ i),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),Real.mul_self_sqrt (hπ i)]
  have hh := Complex.abs_re_le_norm (C * conj (R i))
  rw [norm_mul,Complex.norm_conj] at hh
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity)) (hπ i)).trans_eq ?_
  ring

theorem change_le {ι : Type} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (a : ι → ℝ) (C : ℂ) (R : ι → ℂ) (L : ℝ)
    (he : L = (∑ i, π i * a i^2) * ‖C‖^2 + (∑ i, π i * ‖R i‖^2) +
      ∑ i, π i * (2 * a i * (C * conj (R i)).re)) :
    |Real.sqrt L - rms π R| ≤ Real.sqrt (∑ i, π i * a i^2) * ‖C‖ := by
  let d := Real.sqrt (∑ i, π i * a i^2) * ‖C‖
  have hd : 0 ≤ d := by unfold d; positivity
  have hd2 : d^2 = (∑ i, π i * a i^2) * ‖C‖^2 := by
    unfold d
    rw [mul_pow,Real.sq_sqrt (sum_nonneg fun i _ =>
      mul_nonneg (hπ i) (sq_nonneg _))]
  have hcross := cross_le π hπ a C R
  rw [mul_assoc 2 _ ‖C‖] at hcross
  obtain ⟨hl,hu⟩ := abs_le.mp hcross
  rw [← hd2,← rms_sq hπ R] at he
  have h0 : (rms π R - d)^2 ≤ L := by rw [he]; unfold d; linarith only [hl]
  have h1 : L ≤ (rms π R + d)^2 := by rw [he]; unfold d; linarith only [hu]
  have h2 := Real.sqrt_le_sqrt h0
  rw [Real.sqrt_sq_eq_abs] at h2
  have h3 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (add_nonneg (show 0 ≤ rms π R from Real.sqrt_nonneg _) hd)] at h3
  exact abs_le.mpr ⟨by linarith only [(le_abs_self _).trans h2], by linarith only [h3]⟩

end Cross


/-! ## Deletion in the path norm

The part removed can be an entire signed sum, depending on the word,
with no orthogonality requirement on the remainder.
-/
section Deletion

lemma rms_split {ι : Type} [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (F G H : ι → ℂ) (he : ∀ i, F i = G i + H i) :
    rms π F ≤ rms π G + rms π H := by
  have hn : ‖project π F F‖ = rms π F := by
    rw [project_self hπ,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ rms π F from Real.sqrt_nonneg _)]
  have hv : project π F F = project π F G + project π F H := by
    unfold project
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add,← he]
  exact (le_of_eq hn.symm).trans ((le_of_eq (congrArg (‖·‖) hv)).trans
    ((norm_add_le _ _).trans (add_le_add (norm_project_le hπ _ _) (norm_project_le hπ _ _))))

theorem rms_delete {ι : Type} [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (F G : ι → ℂ) : |rms π F - rms π (F - G)| ≤ rms π G := by
  have h1 := rms_split hπ F (F - G) G (fun i => by simp)
  have h2 := rms_split hπ (F - G) F (-G) (fun i => by simp [sub_eq_add_neg])
  have he : rms π (-G) = rms π G := by simp [rms]
  rw [he] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

theorem rms_total {ι κ : Type} [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (S : Finset κ) (G : κ → ι → ℂ) :
    rms π (∑ j ∈ S, G j) ≤ ∑ j ∈ S, rms π (G j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rms]
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (rms_split hπ _ (G a) (∑ j ∈ S, G j) (fun _ => rfl)).trans (add_le_add le_rfl ih)

def pathNorm :=
  Real.sqrt (∑ b : Word d x.t, liveMass (x.P.toTree hd) b *
      ‖∑ ρ, (postW Q b ρ : ℂ) * (make hd Q ε h p x).kit.model.base.phiAt b ρ u z v‖ ^ 2)

local notation "F₃" => (mean hd Q ε h p x u z v)
local notation "P₃" => (pathNorm hd Q ε h p x u z v)
local notation "B₃" => (Real.sqrt (limitSq hd Q ε h x))

theorem path_nn (b : Word d x.t) : 0 ≤ pw₀ b :=
  mul_nonneg (liveMass_nonneg _ _) (sq_nonneg _)

theorem path_eq (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    P₃ = rms pw₀ F₃ := by
  unfold pathNorm
  rw [square_eq hd Q ε h p x u z v hx hv]
  unfold localSquare
  rw [stationary hd x.P x.Dr p.rb p.bexp x.n x.T (fun b => ‖F₃ b‖ ^ 2)]
  rfl

theorem path_delete (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (G : Word d x.t → ℂ) {δ : ℝ} (hd' : 0 ≤ δ)
    (hG : ∑ b, pw₀ b * ‖G b‖ ^ 2 ≤ δ ^ 2 * limitSq hd Q ε h x) :
    |P₃ - rms pw₀ (F₃ - G)| ≤ δ * B₃ := by
  rw [path_eq hd Q ε h p x u z v hx hv]
  refine (rms_delete (path_nn hd p x) _ _).trans ((Real.sqrt_le_sqrt hG).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd']

theorem square_of_rest (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (G : Word d x.t → ℂ) {δ : ℝ} (hd' : 0 ≤ δ)
    (hG : ∑ b, pw₀ b * ‖G b‖ ^ 2 ≤ δ ^ 2 * limitSq hd Q ε h x)
    (hrest : rms pw₀ (F₃ - G) ≤ (1-δ) * B₃) :
    SquareBound hd Q ε h p x u z v := by
  have hh := (abs_le.mp (path_delete hd Q ε h p x u z v hx hv G hd' hG)).2
  have he : P₃ ≤ B₃ := by linarith only [hh,hrest]
  rw [path_eq hd Q ε h p x u z v hx hv] at he
  have hle := pow_le_pow_left₀ (show 0 ≤ rms pw₀ F₃ from Real.sqrt_nonneg _) he 2
  rw [rms_sq (path_nn hd p x),Real.sq_sqrt (show 0 ≤ limitSq hd Q ε h x from sq_nonneg _)] at hle
  unfold SquareBound
  rw [square_eq hd Q ε h p x u z v hx hv]
  unfold localSquare
  rw [stationary hd x.P x.Dr p.rb p.bexp x.n x.T (fun b => ‖F₃ b‖ ^ 2)]
  exact hle
end Deletion
end CritFPTAS.CA1V2J.P16.Truth.Integrated
end
