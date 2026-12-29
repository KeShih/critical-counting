import CritFPTAS.CA1V2_P16_Moment
import CritFPTAS.CA1V2_P14
import CritFPTAS.CA1V2_P15
import CritFPTAS.RD14LFinal

/-!
# P16. Directional baseline in chronological coordinates

Use P14 at the arrival before the raw letter is known, including
prefixes admitting failing continuations. The same forecast is
available simultaneously at all d slots. Its load is paid with
exactly the B26 sum of D6 directional baseline squares.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
variable {d t m : ℕ}

def complete (hd : 2 ≤ d) (t : ℕ) (l : List (Letter d)) : Word d t :=
  fun j => (l[(Fin.rev j).val]?).getD (Equiv.refl _,⟨0,by omega⟩)

lemma completed_slots (hd : 2 ≤ d) (w : Word d t) (n : ℕ) (hn : n ≤ t)
    (j : ℕ) (hj : j < n) :
    slotChron (complete hd t ((wordToList w).take n)) j = slotChron w j := by
  have ht := hj.trans_le hn
  simp [slotChron,ht,letterAt,complete,wordToList,hj,Fin.rev_rev]

theorem bsl_load {b : ℕ → Fin d → ℂ} {r : ℝ} (_hr : 0 ≤ r)
    (w : Word d t) (lp : Policy d)
    (hb : ∀ j < t, ∀ k, ‖lp ((wordToList w).take j) k‖ ≤ r * ‖b j k‖) :
    variation lp w ≤ (d : ℝ) * r ^ 2 * bslSumW t b := by
  unfold variation bslSumW
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ t))
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (sum_le_sum fun k _ => hb j (mem_range.mp hj) k) 2).trans ?_
  rw [← Finset.mul_sum,mul_pow,mul_comm (d : ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => ‖b j k‖)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Y₀" => (Score.View hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "A₀" => (D7.Cover L₀ p x)

def forecast (q : Y₀) : Policy d := fun l =>
  D6.Bsl x (complete hd x.t l) L₀ ⟨q.2.1,q.2.2,D6.statusOf x X₀ q.1.1⟩ l.length

def point (η : H₀) : Ω L₀ p x :=
  (η,(fun _ => (0,0)),(fun _ _ => 0),(fun _ => 0),
    (fun _ => ⟨0,Nat.succ_pos _⟩),(fun _ => ⟨0,Nat.succ_pos _⟩))

local notation "V₀" => (Score.view hd Q ε h p x)
local notation "B₀" => (forecast hd Q ε h p x)
local notation "pt₀" => (point hd Q ε h p x)

theorem forecast_eq (hx : OK (L₀).K ε p x) (w : Word d x.t)
    (η : H₀) (j : ℕ) (hj : j ≤ x.t) (k : Fin d) :
    B₀ (V₀ η) ((wordToList w).take j) k = bs L₀ p x w (pt₀ η) j k := by
  have hρ : (univ : Finset (Fin x.t → Fin m)).Nonempty := by
    by_contra he
    have hs := postW_sum Q hd w
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨ρ,_⟩ := hρ
  unfold forecast
  rw [List.length_take,wordToList_length,min_eq_left hj]
  exact (out.locl_proof hd Q ε h p x hx _ w ρ ρ (pt₀ η)).2.2.1 j
    (completed_slots hd w j hj) k

def scaled (c : Input hd Q ε h p x) : Input hd Q ε h p x :=
  fun q a u z v l k => c q a u z v l k * B₀ q l k

theorem scaled_variation (hx : OK (L₀).K ε p x) (w : Word d x.t)
    (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (c : Input hd Q ε h p x)
    {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ j < x.t, ∀ k, ‖c (V₀ η) a u z v ((wordToList w).take j) k‖ ≤ r) :
    variation (scaled hd Q ε h p x c (V₀ η) a u z v) w ≤
      (d : ℝ) * r ^ 2 * bslSumW x.t (bs L₀ p x w (pt₀ η)) := by
  apply bsl_load hr
  intro j hj k
  rw [scaled,norm_mul,forecast_eq hd Q ε h p x hx w η j hj.le k]
  exact mul_le_mul_of_nonneg_right (hc j hj k) (norm_nonneg _)

open MeasureTheory

local notation "M₀" => (make hd Q ε h p x)
local notation "μ₀" => (μ L₀ p x)

/-- P15's integrated B26 field prices the variation of any bounded
predictable multiplier on the D6 directional forecasts. -/
theorem integrated_variation (hx : OK (L₀).K ε p x)
    (a : A₀) (u : U3) (z v : ℂ) (c : Input hd Q ε h p x)
    {r α : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ α) (hα : α * (d * r^2) ≤ (L₀).K.c26)
    (hc : ∀ q l k, ‖c q a u z v l k‖ ≤ r) :
    let F := fun η : Ω L₀ p x => bareE x.P Q x.n x.T x.t (fun w _ =>
      Real.exp (α * variation (scaled hd Q ε h p x c (V₀ η.1) a u z v) w))
    Integrable F μ₀ ∧ ∫ η, F η ∂μ₀ ≤
      (L₀).K.C26 * (2 * (x.n : ℝ) + 2) ^ (L₀).K.C26 * Real.exp ((L₀).K.C26 * x.T) := by
  have h_b26 := out.b26_proof hd Q ε h p x hx
  let G := fun q : Y₀ => bareE x.P Q x.n x.T x.t (fun w _ =>
    Real.exp (α * variation (scaled hd Q ε h p x c q a u z v) w))
  let B := fun η : Ω L₀ p x => bareE x.P Q x.n x.T x.t (fun w _ =>
    Real.exp ((L₀).K.c26 * bslSumW x.t (bs L₀ p x w η)))
  refine RD14L.N.int_dom μ₀ (fun η => G (V₀ η.1)) B _
    ((measurable_of_finite G).comp ((Score.view_meas hd Q ε h p x).comp measurable_fst))
    (fun _ => Probe2A5.bareE_nonneg _ _ _ _ _ _ fun _ _ => (Real.exp_pos _).le)
    (fun η => RD14L.N.bareE_mono_bare x.V m x.P Q x.n x.T x.t _ _
      (fun w _ _ => Real.exp_le_exp.mpr ?_)) h_b26.1 h_b26.2
  have hw := scaled_variation hd Q ε h p x hx w η.1 a u z v c hr (fun _ _ k => hc _ _ k)
  refine (mul_le_mul_of_nonneg_left hw ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hα (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end CritFPTAS.CA1V2J.P16.Predict
end
