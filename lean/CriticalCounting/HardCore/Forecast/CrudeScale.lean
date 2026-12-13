import CriticalCounting.HardCore.Forecast.CrudeLog

/-!
# A common cutoff for the static miss, the slot floor and the amplitude bins

The static miss allows δ=R+1 and τ=20Λ. Larger reserves for the
other transport arguments are not ruled out. The same cutoff pays
the raw floor at every grade q ≤ R, with no lower bound on β beyond
positivity and with no relation between β and the number of cells.

Integration notes (review 2026-12-13, accept with caveats). Pure arithmetic about given expressions; 'choose' above is narrative (η, ρ are not Lean objects, β is unused in substance). `static_tax` has the shape of PulseColumns' htax at τ = 20Λ, δ = R+1, but that composite (which also needs δ ≤ γ+1) is not written; floor_slots and bins_enough have no consumer yet. Here L = Λ(R+1), not the paper's L.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-crude-scale (sha256 fa922d9b...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Real

def levelScale (Λ : ℝ) (R : ℕ) := Λ * ((R : ℝ) + 1)
def slotFloor (Λ : ℝ) (R : ℕ) := exp (-(20 * levelScale Λ R))

theorem scale_crude {Λ β : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 0 < β) (hu : β ≤ 1) {m R q : ℕ} (hm : (m:ℝ) ≤ exp Λ) (hq : q ≤ R) :
    crude m q β ≤ exp (4 * levelScale Λ R) := by
  have he : 2 ≤ exp Λ := by linarith [add_one_le_exp Λ]
  have hc : 4 ≤ exp (2*Λ) := by
    rw [two_mul, exp_add]
    exact (by norm_num : (4:ℝ) ≤ 2*2).trans (mul_self_le_mul_self (by norm_num) he)
  have hb : 4 * ((m:ℝ)+1) ≤ exp (4*Λ) := by
    have h : (m:ℝ)+1 ≤ exp (2*Λ) := by
      rw [two_mul, exp_add]
      calc
        _ ≤ exp Λ * 2 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left he (exp_pos Λ).le
    rw [show 4*Λ=2*Λ+2*Λ from by ring,exp_add]
    exact mul_le_mul hc h (by positivity) (exp_pos _).le
  refine (crude_bound hβ hu m q).trans ?_
  calc
    _ ≤ exp (2*Λ) * exp (4*Λ)^q * exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (exp_pos _).le)
        (exp_pos _).le
    _ ≤ exp (4 * levelScale Λ R) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp,levelScale]
      have hx : (q:ℝ) ≤ R := by exact_mod_cast hq
      nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ Λ)]

theorem floor_tax {Λ β : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 0 < β) (hu : β ≤ 1) {m n R q : ℕ} (hm : (m:ℝ) ≤ exp Λ)
    (hn : (n:ℝ) ≤ exp Λ) (hq : q < R) :
    ((m:ℝ) * crude m q β) *
        (2 * (n:ℝ) * exp (-(20*Λ*((R:ℝ)+1)))) ≤ exp (-(14 * levelScale Λ R)) := by
  have hc := scale_crude hΛ hβ hu hm (le_refl q)
  have he : 2 ≤ exp Λ := by linarith [add_one_le_exp Λ]
  calc
    _ ≤ (exp Λ * exp (4 * levelScale Λ q)) *
        (exp Λ * exp Λ * exp (-(20*Λ*((R:ℝ)+1)))) := by
      exact mul_le_mul (mul_le_mul hm hc (crude_nonneg _ _ _) (exp_pos _).le)
        (mul_le_mul_of_nonneg_right (mul_le_mul he hn (Nat.cast_nonneg _) (exp_pos _).le)
          (exp_pos _).le) (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [← exp_add, exp_le_exp, levelScale]
      have hq' : (q:ℝ)+1 ≤ R := by exact_mod_cast (show q+1 ≤ R from hq)
      nlinarith [mul_le_mul_of_nonneg_left hq' (by linarith : 0 ≤ Λ)]

theorem static_tax {Λ β : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 0 < β) (hu : β ≤ 1) {m n R : ℕ} (hm : (m:ℝ) ≤ exp Λ)
    (hn : (n:ℝ) ≤ exp Λ) :
    ∀ q, q < R → ((m:ℝ) * crude m q β) *
        (2 * (n:ℝ) * exp (-(20*Λ*((R:ℝ)+1)))) ≤ 1 := by
  intro q hq
  apply (floor_tax hΛ hβ hu hm hn hq).trans
  rw [exp_le_one_iff]
  unfold levelScale
  have : 0 ≤ Λ := by linarith
  exact neg_nonpos.mpr (by positivity)

theorem floor_slots {Λ β : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 0 < β) (hu : β ≤ 1) {m t n R q : ℕ} (hm : (m:ℝ) ≤ exp Λ)
    (ht : (t:ℝ) ≤ exp Λ) (hn : (n:ℝ) ≤ exp Λ) (hq : q ≤ R) :
    (n:ℝ) * (slotFloor Λ R * (t:ℝ) * crude m q β) ≤ exp (-(14 * levelScale Λ R)) := by
  refine (mul_le_mul hn
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by unfold slotFloor; positivity))
      (scale_crude hΛ hβ hu hm hq) (crude_nonneg _ _ _) (by unfold slotFloor; positivity))
    (mul_nonneg (by unfold slotFloor; positivity) (crude_nonneg _ _ _)) (exp_pos _).le).trans ?_
  simp only [slotFloor, ← exp_add, exp_le_exp, levelScale]
  nlinarith [mul_nonneg (show 0 ≤ Λ by linarith) (Nat.cast_nonneg (α := ℝ) R)]

/-- J ≥ 44Λ(R+1) suffices for the dyadic bins, with ρ=η=slotFloor. -/
theorem bins_enough {Λ β : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 0 < β) (hu : β ≤ 1) {m R q J : ℕ} (hm : (m:ℝ) ≤ exp Λ)
    (hq : q ≤ R) (hJ : 44 * levelScale Λ R ≤ (J:ℝ)) :
    sqrt (crude m q β) ≤ (2:ℝ)^J * slotFloor Λ R := by
  have h2 : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hh : sqrt (crude m q β) ≤ exp (2 * levelScale Λ R) := by
    refine (sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩)
    rw [sq, ← exp_add, show 2 * levelScale Λ R + 2 * levelScale Λ R = 4 * levelScale Λ R by ring]
    exact scale_crude hΛ hβ hu hm hq
  refine hh.trans ?_
  have hpow : (2:ℝ)^J = exp (J * log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [hpow,slotFloor,← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) J)]

end CriticalCounting.ForecastSwap.LiftedPulse
