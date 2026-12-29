import CritFPTAS.CA1V2_P16_Price

/-!
# P16. Predictable squared load

The extension test below uses all continuations of the prefix, including
all permitted next slots. It is therefore predictable even when the
budget depends on the entire bare path. It preserves the original
predictor on every admitted path whenever the unmodified predictor
meets the budget on these paths.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict
open Finset AH SCB25 ReadoutAsm CA2 SCProb SC.Phi
variable {d t m : ℕ}
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev Policy (d : ℕ) := List (Letter d) → Fin d → ℂ

section Budget

variable (good : Word d t → Prop) (budget : Word d t → ℝ) (lp : Policy d)

def fee (l : List (Letter d)) := (∑ i, ‖lp l i‖)^2

def past (l : List (Letter d)) := ∑ j ∈ range l.length, fee lp (l.take j)

def permits (l : List (Letter d)) :=
  ∀ w, good w → l.length < t → (wordToList w).take l.length = l →
    past lp l + fee lp l ≤ budget w

open Classical in
def guard (l : List (Letter d)) : Fin d → ℂ :=
  if permits good budget lp l then lp l else 0

lemma fee_le (l : List (Letter d)) : fee (guard good budget lp) l ≤ fee lp l := by
  unfold fee guard
  split
  · exact le_rfl
  · simpa using sq_nonneg (∑ i, ‖lp l i‖)

lemma past_take (w : Word d t) (n : ℕ) (hn : n ≤ t) :
    past lp ((wordToList w).take n) = ∑ j ∈ range n, fee lp ((wordToList w).take j) := by
  rw [past,List.length_take,wordToList_length,min_eq_left hn]
  refine sum_congr rfl fun j hj => ?_
  rw [List.take_take,min_eq_left (mem_range.mp hj).le]

theorem guarded_variation (w : Word d t) (hw : good w) (hb : 0 ≤ budget w) :
    variation (guard good budget lp) w ≤ budget w := by
  suffices ∀ n ≤ t, ∑ j ∈ range n, fee (guard good budget lp)
      ((wordToList w).take j) ≤ budget w from this t le_rfl
  intro n hn
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have hnt : n < t := hn
    have hl : ((wordToList w).take n).length = n := by
      rw [List.length_take,wordToList_length,min_eq_left hnt.le]
    rw [sum_range_succ]
    by_cases hp : permits good budget lp ((wordToList w).take n)
    · have hnow := hp w hw (by rw [hl]; exact hnt) (by rw [hl])
      rw [past_take lp w n hnt.le] at hnow
      exact le_trans (add_le_add (sum_le_sum fun _ _ => fee_le good budget lp _)
        (fee_le good budget lp _)) hnow
    · have hz : guard good budget lp ((wordToList w).take n) = 0 := if_neg hp
      have hz' : fee (guard good budget lp) ((wordToList w).take n) = 0 := by simp [fee,hz]
      rw [hz',add_zero]
      exact ih hnt.le

/-- With a uniform load estimate the extension test removes no terms
along any good word, even at its last departure. -/
lemma guard_eq (h : ∀ w, good w → variation lp w ≤ budget w)
    (w : Word d t) (hw : good w) {j : ℕ} (hj : j < t) :
    guard good budget lp ((wordToList w).take j) = lp ((wordToList w).take j) := by
  apply if_pos
  intro v hv _ he
  rw [List.length_take,wordToList_length,min_eq_left hj.le] at he
  rw [← he,past_take lp v j hj.le,← sum_range_succ]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun _ _ _ => sq_nonneg _)) (h v hv)

end Budget

section Apply
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "U₀" => (D0.u7 hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "Y₀" => (Score.View hd Q ε h p x)

def Good (w : Word d x.t) := (x.P.bareRun w).isSome ∧ maskBare x.P x.n x.T w ≠ 0

abbrev Input := Y₀ → A₀ → U3 → ℂ → ℂ → Policy d

abbrev Units := Word d x.t → A₀ → Y₀ → ℝ

variable (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)

def allowance (q : Y₀) (a : A₀) (w : Word d x.t) :=
  (τ₀).ξ * (f w a q + C₀ * (1 + SCB26.rObs x.P x.t w))

def play : Input hd Q ε h p x := fun q a u z v =>
  guard (Good x) (allowance hd Q ε h p x f q a) (r q a u z v)

open ConcreteD

def pay (w : Word d x.t) (s : Finset x.V × Finset x.V)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (a : A₀) := f w a (datOf (D7.PS x) K₀ (X₀).toV2 τ,s)

def Paid : Prop :=
  ∀ w, (x.P.bareRun w).isSome → ∀ τ a,
    ∑ s, SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ s * Real.exp ((U₀).choose *
        pay hd Q ε h p x f w s τ a) ≤
      Real.exp ((U₀).choose_spec.choose * (Probe2A5.zWord x.P (D0.path hd ε) w +
        Probe2A5.biasBare x.P w))

def Nonneg : Prop := ∀ w a q, 0 ≤ f w a q

variable (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)

def data (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f) :
    Data hd Q ε h p x where
  eu := pay hd Q ε h p x f
  lp := fun η => play hd Q ε h p x f r (Score.view hd Q ε h p x η)
  nonneg := fun w _ _ a => hf w a _
  moment := hp
  meas := fun w a => (measurable_of_finite (f w a)).comp (Score.view_meas hd Q ε h p x)
  exp_int := fun u z v b =>
    Score.view_integrable hd Q ε h p x (fun q => ∑ a, coverWt L₀ p x a *
      bareE x.P Q x.n x.T x.t (fun w _ => Real.exp
        (2 * linear (play hd Q ε h p x f r q a u z v) w +
        2 * b * (f w a q + C₀ * (1 + SCB26.rObs x.P x.t w)))))

local notation "D₀" => (data hd Q ε h p x f r hf hp)
local notation "E₀" => (scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀)

theorem variation_paid (u : U3) (z v : ℂ) (w : Word d x.t) (hw : Good x w)
    (η : H₀) (a : A₀) :
    variation ((D₀).lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a := by
  have he := scoreB26_ge_one K₀ x.P X₀ (D₀).eu (D₀).nonneg
    (obstacle_ge hd ε) w η a
  exact guarded_variation (Good x) (allowance hd Q ε h p x f (Score.view hd Q ε h p x η) a)
    (r (Score.view hd Q ε h p x η) a u z v) w hw
    (mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le (zero_le_one.trans he))

end Apply
end CritFPTAS.CA1V2J.P16.Predict
end
