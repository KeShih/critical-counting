import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_Truth_cx
import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P16_alt_agy_OptVar
import CritFPTAS.CA1V2_P16K3_Norm_cx_Links
import CritFPTAS.CA1V2_P16_alt_agy_SampleGood
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-!
# P16. Cost-weighted directional increments

The forecast envelope controls a sum over all correction depths at
each issuing position. Even an arbitrarily small fraction of that
envelope suffices on a sufficiently high tail. The depth threshold
is chosen before the finite instance and quadrature. The accompanying
binary-tree test specializes this statement to the U4 corrections in
the counterexamples. For general U4 rows the last section
uses the shifted estimates in P16K3.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Truth
open Finset AH AH.N.RD8S SCB25 ReadoutAsm CA2 SC.Phi P16K
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Decay

/-- Keep half of the residual exponential decay for the sum over r. -/
theorem small_tail {δ ν B : ℝ} (hd : 0 < δ) (hn : ν ≤ δ / 2) (hb : 0 < B) :
    ∃ M : ℕ, ∀ (S : Finset ℕ), (∀ r ∈ S, M ≤ r) →
      ∑ r ∈ S, Real.exp ν ^ (1+r) * Real.exp (-(δ * (r : ℝ))) ≤ B := by
  let q := Real.exp (-δ / 4)
  have hp : 0 < q := Real.exp_pos _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : 0 < Real.exp ν * (1-q)⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr hq))
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (div_pos hb hc) hq
  refine ⟨M,fun S hs => ?_⟩
  have hi (r : ℕ) (hr : r ∈ S) :
      Real.exp ν ^ (1+r) * Real.exp (-(δ * (r : ℝ))) ≤ Real.exp ν * q^M * q^r := by
    calc
      _ ≤ Real.exp ν * q^r * q^r := by
        unfold q
        simp only [← Real.exp_nat_mul,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hq.le (hs r hr)) (Real.exp_pos _).le)
        (pow_nonneg hp.le _)
  have hsum : ∑ r ∈ S, q^r ≤ (1-q)⁻¹ := by
    refine le_trans ?_ (altAgy.geom_sum_le_inv hp.le hq (S.sup id + 1))
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr ?_) (fun _ _ _ => pow_nonneg hp.le _)
    exact Nat.lt_succ_of_le (le_sup (f := id) hi)
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [mul_comm (Real.exp ν),mul_assoc]
  exact ((lt_div_iff₀ hc).mp hM).le

/-- A whole family of depth choices may be summed before squaring. -/
theorem tail_bound {δ ν B : ℝ} (hd : 0 < δ) (hn : ν ≤ δ / 2) (hb : 0 < B) :
    ∃ M : ℕ, ∀ (S : Finset ℕ) (v : ℕ → ℝ) (W : ℝ), 0 ≤ W →
      (∀ r ∈ S, M ≤ r ∧ v r ≤ Real.exp ν ^ (1+r) * (Real.exp (-(δ * (r : ℝ))) * W)) →
      ∑ r ∈ S, v r ≤ B * W := by
  obtain ⟨M,hM⟩ := small_tail hd hn hb
  refine ⟨M,fun S v W hw hs => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM S fun r hr => (hs r hr).1) hw)
  rw [sum_mul]
  exact sum_le_sum fun r hr => by rw [mul_assoc]; exact (hs r hr).2

end Decay

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "δ₀" => (ConcreteD.StopsCst.δW (D0.stops hd ε h))
local notation "ν₀" => (D0.tube hd ε h)
local notation "E₀" => (D0.envelope hd ε h)

/-- A scalar domination test. In particular one may use an arbitrary
subset of levels at each site, changing the slot at each depth. -/
def Dominated (Q : Quadrature d m) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (ν : ℝ) (j : Fin x.t) (r : ℕ) (b : ℝ) :=
  0 ≤ b ∧ ∃ s : Fin d, b ≤ Real.exp ν ^ (1+r) *
    |D6.incrementA x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η)
      (.inr (j.castSucc,s)) r|

theorem directional_tail {A : ℝ} (ha : 0 < A) :
    ∃ M : ℕ, ∀ {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d) (_ : 1 ≤ x.t)
      (w : Word d x.t) (_ : (x.P.bareRun w).isSome)
      (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
      (ν : ℝ) (_ : ν ≤ ν₀) (S : Fin x.t → Finset ℕ) (b : Fin x.t → ℕ → ℝ),
      (∀ j, ∀ r ∈ S j, M ≤ r ∧ Dominated hd ε h Q p x w η ν j r (b j r)) →
      ∑ j, (∑ r ∈ S j, b j r)^2 ≤ A * scoreE hd Q ε h p x w η a := by
  have hd' : 0 < δ₀ := div_pos (D0.levelRate_pos hd) (by norm_num)
  have he := D0.envelope_pos hd ε h
  let B := Real.sqrt (A / E₀)
  have hb : 0 < B := Real.sqrt_pos.2 (div_pos ha he)
  obtain ⟨M,hM⟩ := tail_bound hd' (altAgy.tube_le_deltaW_half hd ε h) hb
  refine ⟨M,?_⟩
  intro m Q p x ht w hw η a ν hν S b hS
  let W := altNamed.Wone hd Q ε h p x w η
  have hW := altNamed.Wone_nonneg hd Q ε h p x w η
  have hj (j : Fin x.t) : (∑ r ∈ S j, b j r)^2 ≤ B^2 * W j.rev ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (sum_nonneg (fun r hr => (hS j r hr).2.1))
    refine hM (S j) (b j) _ (hW _) ?_
    intro r hr
    obtain ⟨hl,_,s,hs⟩ := hS j r hr
    refine ⟨hl,hs.trans ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hν) _)
      ((altAgy.foreTerm_dir_le hd Q ε h p x ht w hw η j s).2 r)
      (abs_nonneg _) (by positivity)
  refine (sum_le_sum fun j _ => hj j).trans ?_
  have hr : ∑ j : Fin x.t, W j.rev ^ 2 = ∑ j, W j ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j => W j ^ 2)
  rw [← mul_sum,hr]
  have hpaid : ∑ j, W j ^ 2 ≤ E₀ * scoreE hd Q ε h p x w η a :=
    altNamed.envelope_paid hd Q ε h p x ht w hw η a
  refine (mul_le_mul_of_nonneg_left hpaid (sq_nonneg B)).trans ?_
  rw [← mul_assoc,show B ^ 2 = A / E₀ from Real.sq_sqrt (div_pos ha he).le,
    div_mul_cancel₀ _ he.ne']

section Products

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product expands as the sum over all sets of issuing sites,
with the depth choices at a site summed independently. -/
def nonemptySum (S : ι → Finset ℕ) (b : ι → ℕ → ℝ) : ℝ :=
  ∑ U ∈ (univ : Finset ι).powerset.erase ∅, ∏ j ∈ U, ∑ r ∈ S j, b j r

theorem sum_products (S : ι → Finset ℕ) (b : ι → ℕ → ℝ) :
    1 + nonemptySum S b = ∏ j, (1 + ∑ r ∈ S j, b j r) := by
  classical
  rw [nonemptySum,prod_one_add,← add_sum_erase _ _ (show (∅ : Finset ι) ∈ univ.powerset by simp),
    prod_empty]

theorem nonemptySum_log (S : ι → Finset ℕ) (b : ι → ℕ → ℝ)
    (hb : ∀ j, ∀ r ∈ S j, 1 ≤ b j r) {B : ℝ}
    (hs : ∑ j, (∑ r ∈ S j, b j r) ^ 2 ≤ B / 2) :
    Real.log (1 + nonemptySum S b ^ 2) ≤ B := by
  have hn (j : ι) (r : ℕ) (hr : r ∈ S j) := zero_le_one.trans (hb j r hr)
  have h0 : 0 ≤ nonemptySum S b :=
    sum_nonneg fun _ _ => prod_nonneg fun j _ => sum_nonneg (hn j)
  have ha : ∑ j, ∑ r ∈ S j, b j r ≤ B / 2 := by
    refine le_trans (sum_le_sum fun j _ => ?_) hs
    by_cases ht : (S j).Nonempty
    · obtain ⟨r,hr⟩ := ht
      exact le_self_pow₀ ((hb j r hr).trans (single_le_sum (hn j) hr)) (by decide)
    simp [not_nonempty_iff_eq_empty.mp ht]
  have hprod : 1 + nonemptySum S b ≤ Real.exp (B/2) := by
    rw [sum_products]
    exact (Real.prod_one_add_le_exp_sum univ fun j => sum_nonneg (hn j)).trans
      (Real.exp_le_exp.mpr ha)
  apply Real.log_le_iff_le_exp (by positivity : 0 < 1 + nonemptySum S b ^ 2) |>.mpr
  calc
    _ ≤ (1 + nonemptySum S b)^2 := by nlinarith
    _ ≤ Real.exp (B/2)^2 := pow_le_pow_left₀ (by positivity) hprod 2
    _ = _ := by rw [sq,← Real.exp_add,add_halves]

end Products

/-- Uniform log bound for a single stretch with arbitrarily many
expensive corrections. The sum includes all nonempty subsets of
times and all depths offered at each selected time. -/
theorem log_stretch {A : ℝ} (ha : 0 < A) :
    ∃ M : ℕ, ∀ {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d) (_ : 1 ≤ x.t)
      (w : Word d x.t) (_ : (x.P.bareRun w).isSome)
      (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
      (ν : ℝ) (_ : ν ≤ ν₀) (S : Fin x.t → Finset ℕ) (b : Fin x.t → ℕ → ℝ),
      (∀ j, ∀ r ∈ S j, 1 ≤ b j r ∧ M ≤ r ∧ Dominated hd ε h Q p x w η ν j r (b j r)) →
      Real.log (1 + nonemptySum S b ^ 2) ≤ A * scoreE hd Q ε h p x w η a := by
  obtain ⟨M,hM⟩ := directional_tail hd ε h (half_pos ha)
  refine ⟨M,?_⟩
  intro m Q p x ht w hw η a ν hν S b hs
  refine nonemptySum_log S b (fun i r hr => (hs i r hr).1) ?_
  exact (hM Q p x ht w hw η a ν hν S b fun i r hr => (hs i r hr).2).trans_eq
    (by ring)

/-! ## Assembly with the paid tail removed

On one fixed fibre, allow all dominant increments at the issuing
sites before estimating the remaining two-copy energy. The log price
of the entire family uses half the square exponent. The residual
estimate is on the signed sum, with no positivity assumptions on
individual placement coefficients.
-/
section Residual
open MeasureTheory SCProb Witness Predict

def TailBudget (M : ℕ) : Prop :=
  ∀ {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d) (_ : 1 ≤ x.t)
    (w : Word d x.t) (_ : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ν : ℝ) (_ : ν ≤ ν₀) (S : Fin x.t → Finset ℕ) (b : Fin x.t → ℕ → ℝ),
    (∀ j, ∀ r ∈ S j, 1 ≤ b j r ∧ M ≤ r ∧ Dominated hd ε h Q p x w η ν j r (b j r)) →
    Real.log (1 + nonemptySum S b ^ 2) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a

theorem budget_exists : ∃ M, TailBudget hd ε h M :=
  log_stretch hd ε h (D0.tolerance_pos hd ε h).1

variable (M : ℕ) (Q : Quadrature d m) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

def Residual (G : H₀ → Prop) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₀, G η → ∀ a : A₀,
    let B := ∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s
    let l := linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w
    let E := scoreE hd Q ε h p x w η a
    ∃ (ν : ℝ) (S : Fin x.t → Finset ℕ) (b : Fin x.t → ℕ → ℝ), ν ≤ ν₀ ∧
      (∀ j, ∀ k ∈ S j, 1 ≤ b j k ∧ M ≤ k ∧ Dominated hd ε h Q p x w η ν j k (b j k)) ∧
      energy hd Q ε h p x η a u z v w ≤
        B^2 * (2 * Real.exp (2*l + (τ₀).χ*E)) * (1 + nonemptySum S b ^ 2)

private lemma combine_budget {W R l C E : ℝ}
    (hR : 0 < R) (hr : Real.log R ≤ C * E) :
    W^2 * (2 * Real.exp (2*l + C*E)) * R ≤
      W^2 * (2 * Real.exp (2*l + 2*C*E)) := by
  refine (mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hR).mp hr) (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,show 2*l + C*E + C*E = 2*l + 2*C*E by ring]

theorem aggregate_of_residual (hM : TailBudget hd ε h M) (ht : 1 ≤ x.t)
    (G : H₀ → Prop) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ)
    (hr : Residual hd ε h M Q p x G r u z v) :
    Aggregate hd Q ε h p x G f₀ r u z v := by
  intro w hw hm η hη a
  obtain ⟨ν,S,b,hν,hb,hs⟩ := hr w hw hm η hη a
  have hp := hM Q p x ht w (x.P.sdl_bareLive_of_live w hw) η a ν hν S b hb
  rw [energy_eq]
  exact hs.trans (combine_budget (by positivity) hp)

def ResidualInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (r : Input hd Q ε h p x) (G : H₀ → Prop), (∀ᵐ η ∂D7.sampleLaw L₀ p x, G η) ∧
      Residual hd ε h M Q p x G r u z v

theorem kbdGoal_of_residual
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
      (M : ℕ), TailBudget hd ε h M → ∀ (Q : Quadrature d m) (p : Par) (x : Instc d),
        OK (plan hd Q ε h).K ε p x → ResidualInterior hd ε h M Q p x) : P16.KbdGoal := by
  apply kbdGoal_of_moment
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨M,hM⟩ := budget_exists hd ε h
  obtain ⟨r,G,hG,hr⟩ := hs hd ε h M hM Q p x hx ht hn hm u hu hu' z hz hz' v hv
  have ht' : 1 ≤ x.t := by omega
  exact ⟨_,G,hG,moment_of_aggregate hd Q ε h p x G _ r
    (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht') u z v
    (aggregate_of_residual hd ε h M Q p x hM ht' G r u z v hr)⟩

end Residual

/-! ## A common normalization on both copies

The coefficient of each placement is still signed. Scale each used
position by the reciprocal of a single price and multiply it by the
common sign there. The residual estimate only involves the sign average,
which also allows cancellations across different placement supports.
-/
section Normalized
open MeasureTheory SCProb Witness Predict Signs

def rate : ℝ := Real.sqrt ((D0.tolerance hd ε h).χ / E₀)

lemma rate_pos : 0 < rate hd ε h :=
  Real.sqrt_pos.mpr (div_pos (D0.tolerance_pos hd ε h).1 (D0.envelope_pos hd ε h))

variable (Q : Quadrature d m) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)
local notation "α₀" => (rate hd ε h)

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "W₀" => (altNamed.Wone hd Q ε h p x w η)

def priceAt (j : Fin x.t) := max 1 (α₀ * W₀ j.rev)
local notation "b₀" => (priceAt hd ε h Q p x w η)

theorem priceAt_ge (j : Fin x.t) : 1 ≤ b₀ j := le_max_left _ _

private lemma bill_bound {χ E D : ℝ} (hD : 0 < D) (hc : 0 < χ) (W : Fin t → ℝ)
    (hw : ∑ j, W j ^ 2 ≤ D * E) :
    bill (fun j : Fin t => max 1 (Real.sqrt (χ/D) * W j.rev)) ≤ Real.exp (χ * E) := by
  let α := Real.sqrt (χ/D)
  have hj (j : Fin t) : (max 1 (α * W j.rev)) ^ 2 ≤ Real.exp (α^2 * W j.rev ^ 2) := by
    rw [← mul_pow]
    rcases le_total (α * W j.rev) 1 with hj | hj
    · rw [max_eq_left hj,one_pow]
      exact Real.one_le_exp (sq_nonneg _)
    rw [max_eq_right hj]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => hj j)).trans ?_
  rw [← Real.exp_sum,← mul_sum,show (∑ j : Fin t, W j.rev ^ 2) = ∑ j, W j ^ 2 from
    Equiv.sum_comp Fin.revPerm (fun j => W j ^ 2)]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg α)).trans_eq ?_
  rw [← mul_assoc, show α ^ 2 = χ / D from Real.sq_sqrt (div_pos hc hD).le,div_mul_cancel₀ _ hD.ne']

theorem bill_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (a : A₀) :
    bill b₀ ≤ Real.exp ((τ₀).χ * scoreE hd Q ε h p x w η a) :=
  bill_bound (D0.envelope_pos hd ε h) (D0.tolerance_pos hd ε h).1 W₀
    (altNamed.envelope_paid hd Q ε h p x ht w hw η a)

/-- Uniform bound on each marked correction including its cost power.
This holds even for sites at which the unscaled correction is unbounded. -/
theorem normalized_level (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {ν : ℝ} (hν : ν ≤ ν₀) (j : Fin x.t) (r : ℕ) (v : ℝ)
    (hv : Dominated hd ε h Q p x w η ν j r v) (s : Bool) :
    v * |bit (b₀ j) s| ≤ Real.exp ν₀ / α₀ * Real.exp (-(δ₀/2 * r)) := by
  obtain ⟨_,k,hk⟩ := hv
  have hα := rate_pos hd ε h
  have hb := zero_lt_one.trans_le (priceAt_ge hd ε h Q p x w η j)
  have he : |bit (b₀ j) s| = (b₀ j)⁻¹ := by
    cases s <;> simp [bit,abs_of_pos (inv_pos.mpr hb)]
  rw [he,← div_eq_mul_inv,div_le_iff₀ hb]
  refine (hk.trans (mul_le_mul_of_nonneg_left
    ((altAgy.foreTerm_dir_le hd Q ε h p x ht w hw η j k).2 r) (by positivity))).trans ?_
  have hv' : Real.exp ν ^ (1+r) * Real.exp (-(δ₀ * (r:ℝ))) ≤
      Real.exp ν₀ * Real.exp (-(δ₀/2 * r)) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hvδ := hν.trans (altAgy.tube_le_deltaW_half hd ε h)
    linarith only [hν, mul_le_mul_of_nonneg_right hvδ (Nat.cast_nonneg (α := ℝ) r)]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hv' (altNamed.Wone_nonneg hd Q ε h p x w η _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 (α₀ * W₀ j.rev))
    (by positivity : 0 ≤ Real.exp ν₀ / α₀ * Real.exp (-(δ₀/2 * r))))
  exact le_of_eq (by field_simp)

local notation "cs₀" => (D8.placements L₀ p x w)
local notation "Idx" => (Fin (List.length cs₀))
local notation "F₀" => (orderFactor hd Q ε h p x)
local notation "π₀" => (orderLaw x.P w)

open Classical in
def issuers (i : Idx) : Finset (Fin x.t) :=
  univ.filter fun j => ∃ e ∈ P7.ordered x ((cs₀).get i),
    e.2.1.pos = j.val ∧ e.2.1.ch = .stop ∧ ∃ g r, e.2.1.term = .u4E g r

variable (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ)
local notation "C₀" => (P16.core hd Q ε h p x η a u z v w)
local notation "U₀" => (issuers hd ε h Q p x w)

/-- The exact normalized square averaged on the biased sign cube.
All placements using j receive the same sign at j. -/
def normalizedCharge (J : Finset (Fin x.t)) :=
  ∑ s, Signs.law b₀ s * supportCharge hd Q ε h p x w
    (fun i => C₀ i * (Signs.mark b₀ (U₀ i) s : ℂ)) J

theorem restore_charge (J : Finset (Fin x.t)) :
    charge hd Q ε h p x η a u z v w J ≤
      bill b₀ * normalizedCharge hd ε h Q p x w η a u z v J := by
  unfold normalizedCharge supportCharge charge
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin x.t → Bool)))]
  refine sum_le_sum fun y _ => ?_
  let c (i : Idx) := C₀ i * (onSet π₀ (F₀ ((cs₀).get i)) J y : ℂ)
  refine (mul_le_mul_of_nonneg_left (restore b₀ U₀ (priceAt_ge hd ε h Q p x w η) c)
    (move_nn x w y)).trans_eq ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he (i : Idx) : c i * (Signs.mark b₀ (U₀ i) s : ℂ) =
      C₀ i * (Signs.mark b₀ (U₀ i) s : ℂ) * (onSet π₀ (F₀ ((cs₀).get i)) J y : ℂ) := mul_right_comm _ _ _
  simp_rw [he]
  ring

def NormalizedLog (G : H₀ → Prop) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₀, G η → ∀ a : A₀,
    let B := ∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s
    let l := linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w
    let E := scoreE hd Q ε h p x w η a
    ∃ (q : Fin x.t → ℝ) (A : ℝ),
      (∀ J : Finset (Fin x.t), (∀ j ∈ J, j.rev.val ∉ permBare x.P w) →
        normalizedCharge hd ε h Q p x w η a u z v J ≤ 2 * Real.exp A * ∏ j ∈ J, q j ^ 2) ∧
      A + ∑ j, Real.log (1 + q j ^ 2) ≤ 2 * (Real.log B + l) + (τ₀).χ * E

theorem log_of_normalized (ht : 1 ≤ x.t)
    (G : H₀ → Prop) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ)
    (hn : NormalizedLog hd ε h Q p x G r u z v) :
    LogCharge hd Q ε h p x G f₀ r u z v := by
  intro w hw hm η hη a
  obtain ⟨q,A,hq,hl⟩ := hn w hw hm η hη a
  let E := scoreE hd Q ε h p x w η a
  refine ⟨q,(τ₀).χ * E + A,fun J hJ => ?_,?_⟩
  · refine (restore_charge hd ε h Q p x w η a u z v J).trans ?_
    refine (mul_le_mul_of_nonneg_left (hq J hJ) (prod_nonneg fun _ _ => sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (bill_le hd ε h Q p x w η ht (x.P.sdl_bareLive_of_live w hw) a)
      (mul_nonneg (by positivity) (prod_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
    rw [Real.exp_add]
    unfold E
    ring
  · rw [add_assoc]
    refine (add_le_add le_rfl hl).trans_eq ?_
    unfold E scoreE
    ring

def NormalizedInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (r : Input hd Q ε h p x) (G : H₀ → Prop), (∀ᵐ η ∂D7.sampleLaw L₀ p x, G η) ∧
      NormalizedLog hd ε h Q p x G r u z v

theorem kbdGoal_of_normalized
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → NormalizedInterior hd ε h Q p x) :
    P16.KbdGoal := by
  apply kbdGoal_of_moment
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨r,G,hG,hr⟩ := hs hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  have ht' : 1 ≤ x.t := by omega
  exact ⟨_,G,hG,moment_of_aggregate hd Q ε h p x G _ r
    (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht') u z v
    (aggregate_of_log hd Q ε h p x G _ r u z v
      (log_of_normalized hd ε h Q p x ht' G r u z v hr))⟩

end Normalized

/-! ## All stopped menus

Use the shifted prices for the U4 rows (P16K3). A single sign at the
issuer is shared by the full D4 menu and by both copies. We can average
on the sign cube before imposing any estimate. In particular there is no
deletion bound for each required component in the next criterion.
-/
namespace Menus
open MeasureTheory SCProb Witness Predict
open P16K3.NormCX altAgy.W2

variable (Q : Quadrature d m) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₁" => (D0.tolerance hd ε h)
local notation "H₁" => (D6.Sample L₀ p x)
local notation "A₁" => (D7.Cover L₀ p x)
local notation "B₁" => (D0.base0 hd ε h)
local notation "s₁" => (D0.small hd ε)

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ)
local notation "cs₁" => (D8.placements L₀ p x w)
local notation "U₁" => (issuers hd ε h Q p x w)
local notation "C₁" => (P16.core hd Q ε h p x η a u z v w)
local notation "q₁" => (Score.view hd Q ε h p x η)

def second (b : Fin x.t → ℝ) : ℝ :=
  ∑ s, Signs.law b s * ∑ y, move x.P w y *
    ‖∑ i, C₁ i * (factor Q L₀ p y ((cs₁).get i) : ℂ) *
        (Signs.mark b (U₁ i) s : ℂ)‖ ^ 2

theorem restore_second (b : Fin x.t → ℝ) (hb : ∀ j, 1 ≤ b j) :
    ∑ y, move x.P w y * ‖fibre hd Q ε h p x η a u z v y‖ ^ 2 ≤
      Signs.bill b * second hd ε h Q p x w η a u z v b := by
  unfold second
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin x.t → Bool)))]
  refine sum_le_sum fun y _ => ?_
  by_cases hm : move x.P w y = 0
  · simp [hm]
  rw [fibre_eq hd Q ε h p x η a u z v w hm]
  let c := fun i => C₁ i * (factor Q L₀ p y ((cs₁).get i) : ℂ)
  refine (mul_le_mul_of_nonneg_left (Signs.restore b U₁ hb c) (move_nn x w y)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun s _ => by unfold c; ring

variable (α : ℝ)

def scale (j : Fin x.t) :=
  Stop.price hd Q ε h p x w q₁ j s₁ α
local notation "b₁" => (scale hd ε h Q p x w η α)

lemma scale_ge (j : Fin x.t) : 1 ≤ b₁ j := le_max_left _ _

/-- Every numerical correction in the original menu, with its actual
cost exponent. No comparison to an unshifted forecast is needed here. -/
theorem menu (ha : 0 < α) (j : Fin x.t) (I : IRec2 d) (g : ℕ)
    (hi : D5.stopGap I.base j.val = g) (hg : 1 ≤ g ∧ g ≤ x.t + 1) (s : Bool) :
    |Signs.bit (b₁ j) s| * Stop.menuWeight hd Q ε h p x w η j g I ν₀ ≤
      (Real.exp ν₀ * ((d : ℝ) - 1)) *
        (Real.exp (-(s₁ * g / 2)) / α / (1 - Real.exp (ν₀ - s₁ / 2))) := by
  have ht := Stop.tilt_lt hd ε h
  have he := Stop.menu_price_at hd Q ε h p x w η j g s₁ α I hi ha hg ht
  rw [Stop.charge,Fin.snoc_castSucc,Real.exp_neg,Real.exp_log (Stop.price_pos ..)] at he
  have hb := zero_lt_one.trans_le (scale_ge hd ε h Q p x w η α j)
  rw [show |Signs.bit (b₁ j) s| = (b₁ j)⁻¹ from by
    cases s <;> simp [Signs.bit,abs_of_pos (inv_pos.mpr hb)]]
  exact he

theorem bill_of_sum {E : ℝ} (hl : ∑ j, Real.log (b₁ j) ≤ E / 16) :
    Signs.bill b₁ ≤ Real.exp (E / 8) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (show 2 * (∑ j, Real.log (b₁ j)) ≤ E / 8 by linarith only [hl]))
  rw [two_mul,Real.exp_add,Real.exp_sum,← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun j _ => by
    rw [sq, Real.exp_log (zero_lt_one.trans_le (scale_ge hd ε h Q p x w η α j))])

private lemma combine {R S L E B : ℝ}
    (hr : R ≤ Real.exp (E / 8))
    (hs : S ≤ B^2 * (2 * Real.exp (2 * L + 15 * E / 8))) (h0 : 0 ≤ R) :
    R * S ≤ B^2 * (2 * Real.exp (2 * L + 2 * E)) := by
  refine ((mul_le_mul_of_nonneg_left hs h0).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))).trans_eq ?_
  rw [show 2*L+2*E = E/8 + (2*L+15*E/8) by ring, Real.exp_add (E/8)]
  ring

variable (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)

/-- A bound on the normalized two-copy energy, with the exact factor
for the averaged signs. It only concerns supported samples. -/
def Test (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₁, altAgy.SampleGood hd Q ε h p x η →
    ∀ a : A₁,
    let B := ∑ t, wt (permBare x.P w) B₁ (τ₁).ρ t
    let L := linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w
    let E := (τ₁).χ * scoreEOf hd Q ε h p x f w η a
    second hd ε h Q p x w η a u z v (scale hd ε h Q p x w η α) ≤
      B^2 * (2 * Real.exp (2 * L + 15 * E / 8))

def Budget : Prop :=
  ∀ w, (x.P.bareRun w).isSome → ∀ η : H₁, altAgy.SampleGood hd Q ε h p x η → ∀ a : A₁,
    (∑ j, Real.log (scale hd ε h Q p x w η α j)) ≤
      (τ₁).χ * scoreEOf hd Q ε h p x f w η a / 16

theorem aggregate (u : U3) (z v : ℂ)
    (hb : Budget hd ε h Q p x α f) (ht : Test hd ε h Q p x α f r u z v) :
    Aggregate hd Q ε h p x (altAgy.SampleGood hd Q ε h p x) f r u z v := by
  intro w hw hm η hy a
  have hl := hb w (x.P.sdl_bareLive_of_live w hw) η hy a
  refine (restore_second hd ε h Q p x w η a u z v _ (scale_ge hd ε h Q p x w η α)).trans ?_
  refine (combine (bill_of_sum hd ε h Q p x w η α hl) (ht w hw hm η hy a)
    (prod_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc 2 (τ₁).χ]
  rfl


variable (β : ℝ)
local notation "R₂" => (Stop.reserve hd Q ε h p x β α)
local notation "f₂" => (enriched hd Q ε h p x R₂)

/-- The two shifted hypotheses are independent of the graph and of
all the observations. On the D7 support the scale is constant. -/
theorem funded (hc : Stop.ShiftCaps hd) (hf : Stop.Funding hd Q ε h β α)
    (ht : 1 ≤ x.t) : Budget hd ε h Q p x α f₂ := by
  intro w hw η hy a
  have hb := Stop.local_budget hd Q ε h p x w η β α a hf.1.le (hf.2.2 p x ht) hw
  rw [Stop.localScale_eq hd Q ε h p x w η β α a hc hf.2.1 hw hy.1 hy.2.2.2,
    Stop.charge_sum] at hb
  exact hb

def Interior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ r : Input hd Q ε h p x, Test hd ε h Q p x α f₂ r u z v

/-- A single remaining estimate on signed placements at the normalized
correction weights. The policy is common to every resampling and sign.
All short lengths, masked words and exceptional samples are discharged. -/
theorem kbdGoal_of_menus
    (hc : ∀ {d : ℕ} (hd : 2 ≤ d), Stop.ShiftCaps hd)
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (β α : ℝ), Stop.Funding hd Q ε h β α → ∀ (p : Par) (x : Instc d),
      OK (plan hd Q ε h).K ε p x → Interior hd ε h Q p x α β) :
    P16.KbdGoal := by
  apply kbdGoal_of_moment
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨β,α,hf⟩ := Stop.funding_exists hd Q ε h (hc hd)
  obtain ⟨r,hr⟩ := hs hd Q ε h β α hf p x hx ht hn hm u hu hu' z hz hz' v hv
  have ht' : 1 ≤ x.t := by omega
  have hb := funded hd ε h Q p x α β (hc hd) hf ht'
  exact ⟨_,_,altAgy.sampleLaw_sampleGood_ae hd Q ε h p x,
    moment_of_aggregate hd Q ε h p x _ _ r (enriched_nn hd Q ε h p x _)
      (enriched_paid hd Q ε h p x _ ht') u z v
      (aggregate hd ε h Q p x α _ r u z v hb hr)⟩

/-! The positive strings of numerical U4 corrections in combination.md
§1.1. At a fixed terminal and fixed other word data the gaps determine
the translations. The sites and receiving records below may depend
on the whole vector of gaps. The factor ρ is the per-link allowance
for all factors outside the numerical menu. -/
section Strings

def front : ℝ := (Real.exp ν₀ * ((d : ℝ) - 1)) / α / (1 - Real.exp (ν₀ - s₁ / 2))

def gapSum : ℝ := front hd ε h α * (1 - Real.exp (-(s₁ / 4)))⁻¹

lemma front_pos (ha : 0 < α) : 0 < front hd ε h α := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (div_pos (mul_pos (Real.exp_pos _) (by linarith)) ha)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr (Stop.tilt_lt hd ε h))))

lemma gapSum_pos (ha : 0 < α) : 0 < gapSum hd ε h α :=
  mul_pos (front_pos hd ε h α ha) (inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (D0.small_pos hd h) (by norm_num))))))

theorem menu_with_span (ha : 0 < α) (j : Fin x.t) (I : IRec2 d) (m : Fin (x.t+1))
    (hi : D5.stopGap I.base j.val = m.val+1) (s : Bool) :
    |Signs.bit (b₁ j) s| *
      (Real.exp (s₁ * ((m.val+1 : ℕ) : ℝ) / 4) *
        Stop.menuWeight hd Q ε h p x w η j (m.val+1) I ν₀) ≤
      front hd ε h α * Real.exp (-(s₁/4)) ^ m.val := by
  have hm := menu hd ε h Q p x w η α ha j I (m.val+1) hi ⟨Nat.succ_pos _,m.isLt⟩ s
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  have he : Real.exp (s₁ * ((m.val+1 : ℕ) : ℝ) / 4) *
        Real.exp (-(s₁ * ((m.val+1 : ℕ) : ℝ) / 2)) ≤ Real.exp (-(s₁/4)) ^ m.val := by
    rw [← Real.exp_add,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [D0.small_pos hd h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (front_pos hd ε h α ha).le)
  unfold front
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ac_rfl)

abbrev Gaps (x : Instc d) (k : ℕ) := Fin k → Fin (x.t+1)

/-- The entire string carries just one mark on its set of issuers. -/
def string (ρ : ℝ) (s : Fin x.t → Bool) {k : ℕ} (G : Gaps x k)
    (J : Fin k → Fin x.t) (I : Fin k → IRec2 d) :=
  |Signs.mark b₁ (univ.image J) s| *
    ∏ i, ρ * (Real.exp (s₁ * (((G i).val+1 : ℕ) : ℝ) / 4) *
      Stop.menuWeight hd Q ε h p x w η (J i) ((G i).val+1) (I i) ν₀)

/-- Sum all gaps and all correction depths, with a positive exponential
tilt on the entire span. No bound on the number of sites in a string. -/
theorem strings (ha : 0 < α) {ρ : ℝ} (hr : 0 ≤ ρ) (s : Fin x.t → Bool)
    {k : ℕ} (S : Finset (Gaps x k)) (J : Gaps x k → Fin k → Fin x.t)
    (I : Gaps x k → Fin k → IRec2 d)
    (hj : ∀ G ∈ S, Function.Injective (J G))
    (hi : ∀ G ∈ S, ∀ i, D5.stopGap (I G i).base (J G i).val = (G i).val+1) :
    ∑ G ∈ S, string hd ε h Q p x w η α ρ s G (J G) (I G) ≤
      (ρ * gapSum hd ε h α)^k := by
  let q := Real.exp (-(s₁/4))
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (D0.small_pos hd h) (by norm_num)))
  have hc := front_pos hd ε h α ha
  let f (m : Fin (x.t+1)) := ρ * (front hd ε h α * q^m.val)
  have hn (m) : 0 ≤ f m := by unfold f; positivity
  have hh (G) (hG : G ∈ S) :
      string hd ε h Q p x w η α ρ s G (J G) (I G) ≤ ∏ i, f (G i) := by
    rw [string,Signs.mark,prod_image (hj G hG).injOn,Finset.abs_prod,← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg hr (mul_nonneg (Real.exp_pos _).le (Stop.menuWeight_nn ..)))) ?_
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (menu_with_span hd ε h Q p x w η α ha (J G i) (I G i) (G i) (hi G hG i) _) hr
  refine (sum_le_sum hh).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun G _ _ => prod_nonneg fun i _ => hn (G i))).trans ?_
  rw [← Fintype.prod_sum (fun _ : Fin k => f),prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ (sum_nonneg fun m _ => hn m)
  unfold f gapSum
  rw [← mul_sum,← mul_sum,Fin.sum_univ_eq_sum_range (fun i => q^i)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (altAgy.geom_sum_le_inv hq.le h1 _) hc.le) hr

/-- Uniform in every finite truncation and in the actual subset of
admissible gap patterns. -/
theorem strings_total (ha : 0 < α) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hρ : ρ * gapSum hd ε h α ≤ 1/2) (s : Fin x.t → Bool)
    (N : ℕ) (S : ∀ k, Finset (Gaps x k)) (J : ∀ k, Gaps x k → Fin k → Fin x.t)
    (I : ∀ k, Gaps x k → Fin k → IRec2 d)
    (hj : ∀ k, ∀ G ∈ S k, Function.Injective (J k G))
    (hi : ∀ k, ∀ G ∈ S k, ∀ i, D5.stopGap (I k G i).base (J k G i).val = (G i).val+1) :
    ∑ k ∈ range N, (if 1 ≤ k then
      ∑ G ∈ S k, string hd ε h Q p x w η α ρ s G (J k G) (I k G) else 0) ≤
      2 * (ρ * gapSum hd ε h α) := by
  refine le_trans ?_ (altAgy.geom_sum_pos_le
    (mul_nonneg hr (gapSum_pos hd ε h α ha).le) hρ N)
  refine sum_le_sum fun k _ => ?_
  split
  · exact strings hd ε h Q p x w η α ha hr s (S k) (J k) (I k) (hj k) (hi k)
  exact le_rfl

end Strings

end Menus
end CritFPTAS.CA1V2J.P16.Truth
end
