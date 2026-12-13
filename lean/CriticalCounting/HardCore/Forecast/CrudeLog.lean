import CriticalCounting.HardCore.Forecast.RawPulse

/-!
# Uniform bound for crude log-vacancy costs on every residual

The shifted likelihood term may see continuations outside the true
fresh law. The bound here needs no incoming port, support, admissibility
or chronology. Deletion of a vertex already absent is allowed.

Integration notes (review). Status: sound; elementary bounds, no cost model. (i) ell_hc_bound/ell_difference (d >= 2): ell(hcAngle S x) is in [-2, 0] for every residual and every site, absent sites included, by cosh^2 <= 1 + lamC <= 5. So |ell(.S) - ell(.T)| <= 2 with no port, support, admissibility or chronology hypothesis. With scan_eq this bounds every ordered log pulse (each term and the whole telescoped sum) by 2, uniformly in the word length and also off the tilt support. (ii) crude_bound (0 < beta <= 1): crude m q beta <= 4e(4(m+1))^q, so log(m * crude) = O(1 + q log(m+1)). Relation to open items: this quantifies RawPulse (iv) and the crude constant in PulseColumns' htax. htax holds once tau*delta >= log(2|V|) + log(4e * cells) + (R-1) log(4(cells+1)). Combined with RawPulse.cost_crude it gives the crude hlog with W = (|st.S|+1) * cells * crude, which is n^{O(R)}. That makes precise the claim that hlog 'holds trivially only with a crude W', and confirms that the content is W = L^{O(1)}. Not written: the logWord entry bound, logCost <= m * crude, the crude hlog lemma, and the htax discharge. crude_bound ignores beta and 1/j!. It is not the bound 4 sum_j (4m beta^2)^j/(j!)^2 quoted in RawPulse (iv), which is still unproved, and when 4m beta^2 <= 1 the true crude value is O(1). The heading 'Uniform bound for crude log-vacancy costs' overstates the content: no cost is bounded here, only ell differences and the constant crude. Not closed: hlog, hmult, hX, hclock, (U14).

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-crude-log (sha256 b1540a83...; one <;> replaced); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset Real

private theorem five_exp : (5 : ℝ) ≤ exp 2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2+1) (add_one_le_exp (1/2)) 4
  rw [← exp_nat_mul] at h
  norm_num at h
  exact (show (5 : ℝ) ≤ 81 / 16 by norm_num).trans h

theorem ell_angF_bound {d k : ℕ} (hd : 2 ≤ d) (y : Fin k → ℝ) :
    -2 ≤ ell (angF (lamC d) y) ∧ ell (angF (lamC d) y) ≤ 0 := by
  have h : cosh (angF (lamC d) y)^2 ≤ 5 := by
    unfold angF
    rw [cosh_sq', sinh_arsinh, mul_pow, sq_sqrt (lamC_pos hd).le]
    have hp := mul_le_of_le_one_right (lamC_pos hd).le
      (pow_le_one₀ (prod_sech_pos y).le (prod_sech_le_one y) (n := 2))
    linarith only [hp, lamC_le_four hd]
  have h1 := (log_le_iff_le_exp (pow_pos (cosh_pos _) 2)).mpr (h.trans five_exp)
  rw [log_pow, Nat.cast_ofNat] at h1
  have h0 := log_nonneg (one_le_cosh (angF (lamC d) y))
  unfold ell
  constructor <;> linarith only [h1,h0]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

theorem ell_hc_bound (hd : 2 ≤ d) (S : Finset V) (x : V) :
    -2 ≤ ell (hcAngle G (lamC d) S x) ∧ ell (hcAngle G (lamC d) S x) ≤ 0 := by
  by_cases hx : x ∈ S
  · rw [hcAngle_eq_angF (lamC_pos hd).le hx (aliveNbrs (G := G) S x)
      (sdiff_aliveNbrs S x) le_rfl]
    exact ell_angF_bound hd _
  simp [hcAngle, hx]

theorem ell_difference (hd : 2 ≤ d) (S T : Finset V) (x : V) :
    |ell (hcAngle G (lamC d) S x) - ell (hcAngle G (lamC d) T x)| ≤ 2 := by
  have ha := ell_hc_bound (G := G) hd S x
  have hb := ell_hc_bound (G := G) hd T x
  exact abs_le.mpr ⟨by linarith,by linarith⟩


section Growth

open Triangular

/-- A geometric tilting bound on all subsets; no enumeration by grades. -/
private theorem powered (m : ℕ) : (∑ T : Finset (Fin m),
    ((m : ℝ) + 1)⁻¹ ^ T.card) ≤ exp 1 := by
  let p := ((m : ℝ) + 1)⁻¹
  have h := Finset.prod_add_one (f := fun _ : Fin m => p) univ
  simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ] at h
  have hp : 0 < p := by unfold p; positivity
  change (∑ T : Finset (Fin m), p ^ T.card) ≤ exp 1
  rw [← h]
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ p + 1) (add_one_le_exp p) m).trans ?_
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  rw [show p = ((m:ℝ)+1)⁻¹ from rfl, ← div_eq_mul_inv]
  exact (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr (by linarith)

/-- Crude costs are uniformly bounded by 4e(4(m+1))^q.
This gives logarithmic cost O(1+q log(m+1)) in the physical regime. -/
theorem crude_bound {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (m q : ℕ) :
    crude m q β ≤ 4 * (4 * ((m:ℝ)+1)) ^ q * exp 1 := by
  let p := ((m : ℝ)+1)⁻¹
  let z := 4 * ((m : ℝ)+1)
  have hp : 0 < p := by unfold p; positivity
  have hz : 1 ≤ z := by unfold z; linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hpz : z * p = 4 := by
    unfold z p
    rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hw (k : ℕ) : weight β k ≤ 1 := by
    unfold weight
    refine (div_le_one (by positivity : 0 < Real.sqrt (k.factorial : ℝ))).mpr ?_
    refine (pow_le_one₀ hβ.le hβ1).trans ?_
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.factorial_pos k)
  have hpt (T : Finset (Fin m)) (hT : T ∈ PositiveStack.cuts m q) :
      (weight β T.card * (2 ^ T.card * 2))^2 ≤
        4 * z^q * p^T.card := by
    have hW := pow_le_one₀ (weight_pos hβ T.card).le (hw T.card) (n := 2)
    have hk : T.card ≤ q := (mem_filter.mp hT).2
    calc
      _ = (weight β T.card)^2 * (2 ^ T.card * 2)^2 := mul_pow _ _ _
      _ ≤ 1 * (2 ^ T.card * 2 : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = 4 * z ^ T.card * p ^ T.card := by
        rw [mul_assoc (4:ℝ) (z ^ T.card), ← mul_pow z p T.card, hpz, mul_pow, ← pow_mul,
          Nat.mul_comm T.card 2, pow_mul]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk) (by norm_num)) (pow_nonneg hp.le _)
  unfold crude
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold z; positivity)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
    (powered m)

end Growth

end CriticalCounting.ForecastSwap.LiftedPulse
