import CritFPTAS.CA1V2_P16K3_ReqSeries

/-! A common radius for the two role series, incoming trees and walls.

The parameters in the radius are fixed before the energy or any finite
collection is chosen. The estimates of G5 and G10 use the same coefficient
at each coordinate of a nonempty orbit. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLedger
open ReqSeries
set_option autoImplicit false
set_option maxHeartbeats 850000

def loss (β : ℝ) := max 1 (moment 8 β * Real.exp β)

theorem loss_ge (β : ℝ) : 1 ≤ loss β := le_max_left _ _

theorem g10_decay {β κ M : ℝ} (hb : 0 < β) (hk : 64 * β ≤ κ) (hM : 0 ≤ M) :
    (1 + 2*M)^4 * Real.exp (-κ*M) ≤ loss β * Real.exp (-(63*β)*M) := by
  have h : 1+2*M ≤ (1+M)^2 := by linarith only [sq_nonneg M]
  have h₁ : (1+2*M)^4 ≤ (1+M)^8 := by
    rw [show (8 : ℕ) = 2*4 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
    ((geometric_decay hb hk hM).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

theorem g5_decay {β κ M : ℝ} (hb : 0 < β) (hk : 64 * β ≤ κ) (hM : 0 ≤ M) :
    (1 + 2*M)^4 * Real.exp (-(2*κ)*M) ≤ (loss β * Real.exp (-(63*β)*M))^2 := by
  have hp : 1 ≤ (1+2*M)^2 := one_le_pow₀ (by linarith only [hM])
  have h : (1+2*M)^2 ≤ (1+2*M)^4 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul]
    exact le_self_pow₀ hp (by decide)
  have h₂ := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (g10_decay hb hk hM)) 2
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h₂
  norm_num only [Nat.cast_ofNat, show (2:ℕ) * 2 = 4 from rfl] at h₂
  rw [show -(2*κ)*M = 2*(-κ*M) by ring]
  exact h₂

theorem g10_power {β κ M A E : ℝ} {n : ℕ}
    (hb : 0 < β) (hk : 64 * β ≤ κ) (hM : 0 ≤ M)
    (ha : 0 ≤ A) (hE : 0 ≤ E) (hn : n ≠ 0) :
    A^n * (1+2*M)^4 * Real.exp (-κ*M) * E ≤
      (A * loss β)^n * Real.exp (-(63*β)*M) * E := by
  apply mul_le_mul_of_nonneg_right _ hE
  rw [mul_assoc (A^n), mul_pow A, mul_assoc (A^n)]
  refine mul_le_mul_of_nonneg_left ((g10_decay hb hk hM).trans ?_) (pow_nonneg ha _)
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (loss_ge β) hn) (Real.exp_pos _).le

theorem g5_power {β κ M A E : ℝ} {n : ℕ}
    (hb : 0 < β) (hk : 64 * β ≤ κ) (hM : 0 ≤ M)
    (ha : 0 ≤ A) (hE : 0 ≤ E) (hn : n ≠ 0) :
    (A^n * (1+2*M)^2 * Real.exp (-κ*M))^2 * E ≤
      ((A * loss β)^n * Real.exp (-(63*β)*M))^2 * E := by
  have hp : 1 ≤ (1+2*M)^2 := one_le_pow₀ (by linarith only [hM])
  have ht : (1+2*M)^2 ≤ (1+2*M)^4 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul]
    exact le_self_pow₀ hp (by decide)
  apply mul_le_mul_of_nonneg_right _ hE
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_assoc (A^n), mul_pow A, mul_assoc (A^n)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht
    (Real.exp_pos _).le).trans ((g10_decay hb hk hM).trans ?_)) (pow_nonneg ha _)
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (loss_ge β) hn) (Real.exp_pos _).le

def t (σ : ℝ) := Real.exp σ - 1
def J₀ (σ : ℝ) := 4 + 2 * t σ ^ 2
def wallFactor (σ : ℝ) := 1 + J₀ σ / (σ * t σ)
def target (σ χ : ℝ) := min (χ/8) (min (Real.sqrt (χ/2)) (t σ * Real.sqrt (χ / (128 * J₀ σ))))
def y (p : Rates) (C ν : ℝ) := C * U p * Real.sqrt ν
def Xload (p : Rates) (C ν E : ℝ) := (4 * y p C ν)^2 * E
def Ywall (Cwall ν E : ℝ) := Cwall * ν * E

variable {σ χ Cin Cwall growth C ν E : ℝ} {p : Rates}

theorem t_pos (hs : 0 < σ) : 0 < t σ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)

theorem J₀_pos (σ : ℝ) : 0 < J₀ σ := by unfold J₀; positivity

theorem wallFactor_pos (hs : 0 < σ) : 0 < wallFactor σ := by
  have ht := t_pos hs
  have hj := J₀_pos σ
  unfold wallFactor
  positivity

theorem target_pos (hs : 0 < σ) (hχ : 0 < χ) : 0 < target σ χ := by
  have ht := t_pos hs
  have hj := J₀_pos σ
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem y_nonneg (hp : Ready p) (hC : 0 ≤ C) (ν : ℝ) : 0 ≤ y p C ν :=
  mul_nonneg (mul_nonneg hC (U_pos hp).le) (Real.sqrt_nonneg _)

/-- Cin and C are the incoming and orbit multipliers before the common U.
Clamping the four external bounds below by one allows zero coefficients. -/
def cap (p : Rates) (χ Cin Cwall growth C : ℝ) :=
  min (ReqSeries.cap p (max 1 Cin) p.σ)
    (min (ReqSeries.cap p (max 1 C) (min (1/2) (target p.σ χ / 4)))
      (min (1 / (2 * max 1 growth)) ((χ/128) / (max 1 Cwall * wallFactor p.σ))))

theorem cap_pos (hp : Ready p) (hχ : 0 < χ) (Cin Cwall growth C : ℝ) :
    0 < cap p χ Cin Cwall growth C := by
  have ht := target_pos hp.hσ hχ
  have hw := wallFactor_pos hp.hσ
  refine lt_min (ReqSeries.cap_pos hp (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hp.hσ)
    (lt_min (ReqSeries.cap_pos hp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (lt_min (by norm_num) (by positivity))) (lt_min ?_ ?_))
  · have hg : 0 < max 1 growth := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  · have hc : 0 < max 1 Cwall := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity

/-- The six scalar bounds of the common radius. -/
theorem budget (hp : Ready p) (hχ : 0 < χ) (hν : 0 ≤ ν)
    (hcap : ν ≤ cap p χ Cin Cwall growth C) :
    Cin * U p * Real.sqrt ν ≤ p.σ ∧
    ν * Dstar p ≤ 1/2 ∧ ν * growth ≤ 1/2 ∧ y p C ν ≤ 1/2 ∧
    4 * y p C ν ≤ target p.σ χ ∧ Cwall * ν * wallFactor p.σ ≤ χ/128 := by
  unfold cap at hcap
  rw [le_min_iff,le_min_iff,le_min_iff] at hcap
  obtain ⟨h₁,h₂,hg,hw⟩ := hcap
  have hh : ∀ z : ℝ, 0 < max 1 z := fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht := target_pos hp.hσ hχ
  obtain ⟨hd,hi⟩ := ReqSeries.budget hp (hh Cin) hp.hσ.le h₁
  have hz : 0 ≤ min (1/2) (target p.σ χ / 4) := le_min (by norm_num) (by positivity)
  have hy := (ReqSeries.budget hp (hh C) hz h₂).2
  have hmul : ∀ z : ℝ, z * U p * Real.sqrt ν ≤ max 1 z * U p * Real.sqrt ν :=
    fun _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (U_pos hp).le) (Real.sqrt_nonneg _)
  have hy' := le_min_iff.mp ((hmul C).trans hy)
  refine ⟨(hmul Cin).trans hi,hd,?_,hy'.1,?_,?_⟩
  · have h := (le_div_iff₀ (mul_pos zero_lt_two (hh growth))).mp hg
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 growth) hν).trans
      (by linarith only [h])
  · unfold y
    linarith only [hy'.2]
  · have hf := wallFactor_pos hp.hσ
    have h := (le_div_iff₀ (mul_pos (hh Cwall) hf)).mp hw
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 Cwall) hν) hf.le).trans ?_
    rw [mul_comm (max 1 Cwall) ν,mul_assoc]
    exact h

/-- Each summand of the first inequality uses at most half its budget.
The order of the three conclusions agrees with the numerical arguments of
ReqRole.grouped_cost. -/
theorem costs {a : ℝ} (hs : 0 < σ) (hχ : 0 ≤ χ) (hE : 0 ≤ E)
    (ha : 0 ≤ a) (hpath : 4*a ≤ target σ χ)
    (hwall : Cwall * ν * wallFactor σ ≤ χ/128) :
    (let t := Real.exp σ - 1
     (4 + 2*t^2) * ((4*a)^2 * E / t^2 + Cwall * ν * E / σ / t) +
       Cwall * ν * E ≤ χ * E / 64) ∧
    4*a * E ≤ χ * E / 8 ∧ (4*a)^2 * E ≤ χ * E / 2 := by
  have ht := t_pos hs
  have hj := J₀_pos σ
  have ha' : 0 ≤ 4*a := by positivity
  obtain ⟨hb,hrest⟩ := le_min_iff.mp hpath
  obtain ⟨hx,htx⟩ := le_min_iff.mp hrest
  have hx' : (4*a)^2 ≤ χ/2 :=
    (pow_le_pow_left₀ ha' hx 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsq := pow_le_pow_left₀ ha' htx 2
  rw [mul_pow (t σ),Real.sq_sqrt (by positivity : 0 ≤ χ/(128*J₀ σ))] at hsq
  have hload : J₀ σ * ((4*a)^2 / (t σ)^2) ≤ χ/128 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq
      (sq_nonneg (t σ))) hj.le).trans_eq ?_
    field_simp
  refine ⟨?_,(mul_le_mul_of_nonneg_right hb hE).trans_eq (by ring),
    (mul_le_mul_of_nonneg_right hx' hE).trans_eq (by ring)⟩
  change J₀ σ * ((4*a)^2 * E / (t σ)^2 + Cwall * ν * E / σ / t σ) +
    Cwall * ν * E ≤ χ * E / 64
  calc
    _ = (J₀ σ * ((4*a)^2 / (t σ)^2) + Cwall * ν * wallFactor σ) * E := by
      unfold wallFactor
      rw [div_mul_eq_div_div (J₀ σ) σ (t σ)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hload hwall) hE).trans_eq (by ring)

theorem grouped_cost (hp : Ready p) (hχ : 0 < χ) (hC : 0 ≤ C)
    (hν : 0 ≤ ν) (hcap : ν ≤ cap p χ Cin Cwall growth C) (hE : 0 ≤ E) :
    (let t := Real.exp p.σ - 1
     (4 + 2*t^2) * (Xload p C ν E / t^2 + Ywall Cwall ν E / p.σ / t) +
       Ywall Cwall ν E ≤ χ * E / 64) ∧
    4 * y p C ν * E ≤ χ * E / 8 ∧ Xload p C ν E ≤ χ * E / 2 := by
  obtain ⟨_,_,_,_,hpath,hw⟩ := budget hp hχ hν hcap
  exact costs hp.hσ hχ.le hE (y_nonneg hp hC ν) hpath hw

end CritFPTAS.CA1V2J.P16.P16K3.ReqLedger
end
