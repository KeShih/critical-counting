import CritFPTAS.SCPositiveN_f3core
import CritFPTAS.SCPositiveN_f5
import CritFPTAS.SCPositiveN_ext_sup
import CritFPTAS.SCPositiveN_nlcore

/-!
# SC-POSITIVE node `[NL-EARLY]` from `[CYCLE]` and POS-U (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (plan) and §16 (result). Proves
`nl_early_proof : PosCycleStmt d → PosUStmt d → PosNLEarlyStmt d` (frozen statement
`SCPositiveStmts.lean:443`). Source (positive.md §5): "Through time one, replace the graph in these
upper bounds by the entire graph. Using (F5), the comparison of `ρ` above and the cycle estimate
after (F5), the cost is at most `C(Σ_xρ_xf(x)²+𝓔(f)) ≤ C(‖τ‖_2²+h^⊤U^τh)`" (Route B: `ρ = τ`).

Steps (all proved here; AI work, not human-reviewed):
1. **Monotonicity in the graph** (`nlearly_extUN_subG_le`, `nlearly_extDart_subG_le`):
   `extDart (subG G J) ≤ extDart G` by induction on the fuel (the fuel `|V|+1−2` is the same, since
   `subG G J` lives on the same vertex type; each node of the extension tree has fewer children;
   `cubInv_mono`, `Real.rpow_le_rpow`).
2. **The graph replaced by the entire graph** (`nlearly_aBound_le`):
   `0 ≤ aBound h J x ≤ h_x + Σ_{y∼x} f(y)` (`extDart_le_fPos`), `f = fPos G d q c C₄ h`.
3. **Neighbour shifts** (`nlearly_sq_le`): `(h_x + Σ_{y∼x}f(y))² ≤ (2+4(d+1)²)f(x)² +
   4(d+1)Σ_{y∼x}(f(x)−f(y))²` (Cauchy–Schwarz `sq_sum_le_card_mul_sum_sq`,
   `f(y)² ≤ 2f(x)² + 2(f(x)−f(y))²`), summed with `SCGen.energyP0_eq`.
4. **Reveal law** (`nlearly_revealP_sum`): `Σ_J revealP ρ t J = 1` (`Fintype.prod_add`), so
   `Σ_{J∋x} revealP ≤ 1` (`revealP_nonneg`); with `τ ≤ 1` the integrand is
   `≤ (2+4(d+1)²)Σ_xτ_xf(x)² + 8(d+1)²𝓔(f)` for every `t > 0`, and `|(0,1]| = 1`.
5. **(F5) and the M-bound**: (F5) by `f5_proof hd (ext_sup_proof hd)`;
   `Σ_xτ_xf(x)² ≤ ‖τ‖₂‖f²‖₂ ≤ ‖τ‖₂√(C₅M)`; `M ≤ C(h^⊤U^τh + ‖τ‖₂²)` exactly as step (3) of
   `f3_core_proof` (`form_amgm`, `dot_mulVec_symm`, `mbound_scalar`, (F1) from `h_U`, the cycle
   estimate from `h_cycle`) at `b = h`; finally `‖τ‖₂√(C₅M) ≤ ‖τ‖₂² + C₅M`.

Reused (exact names): `extUN`, `extUN_nonneg`, `extDart_nonneg`, `extDart_le_fPos`, `b_le_fPos`,
`energyP0_nonneg`, `degDefect_nonneg`, `posQ_nonneg`, `posM_symm` (`SCPositiveBasic`);
`cubInv_mono`, `extArg_nonneg`, `ext_sup_proof` (`SCPositiveN_ext_sup`); `f5_proof`
(`SCPositiveN_f5`); `dot_mulVec_eq₂`, `dot_mulVec_symm`, `form_amgm`, `mbound_scalar`
(`SCPositiveN_f3core`); `revealP_nonneg` (`SCPositiveN_nlcore`); `SCGen.energyP0_eq` (root);
Mathlib `Fintype.prod_add`, `sq_sum_le_card_mul_sum_sq`, `Real.sum_mul_le_sqrt_mul_sqrt`,
`MeasureTheory.setLIntegral_mono'`, `MeasureTheory.setLIntegral_const`, `Real.volume_Ioc`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix MeasureTheory

section nlearly_aux

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {q c C₄ : ℝ} {b : V → ℝ}

/-- **Monotonicity in the graph** (positive.md §5 "replace the graph in these upper bounds by the
entire graph"): on the induced subgraph `subG G J` (same vertex type, hence the same fuel) every
node of the extension tree has fewer children, so every value is smaller. -/
lemma nlearly_extUN_subG_le (hc : 0 < c) (hq : 0 < q) (hC₄ : 0 ≤ C₄) (hb0 : ∀ x, 0 ≤ b x)
    (J : Finset V) : ∀ (n : ℕ) (l : List V),
      extUN (subG G J) d q c C₄ b n l ≤ extUN G d q c C₄ b n l := by
  intro n
  induction n with
  | zero => intro l; simp [extUN]
  | succ n ih =>
    intro l
    rcases l with _ | ⟨v, hist⟩
    · simp [extUN]
    · simp only [extUN]
      refine cubInv_mono hc (extArg_nonneg d hC₄ hb0 v _ _ fun w =>
        extUN_nonneg (subG G J) d q c C₄ b n _) ?_
      refine add_le_add le_rfl (Real.rpow_le_rpow ?_ (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.2 (Nat.cast_nonneg d))) (by positivity))
      · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
          (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (extUN_nonneg (subG G J) d q c C₄ b n _) _)
      · calc ∑ w ∈ ((subG G J).neighborFinset v).filter (fun w => w ∉ v :: hist),
              extUN (subG G J) d q c C₄ b n (w :: v :: hist) ^ q
            ≤ ∑ w ∈ ((subG G J).neighborFinset v).filter (fun w => w ∉ v :: hist),
                extUN G d q c C₄ b n (w :: v :: hist) ^ q :=
              Finset.sum_le_sum fun w _ => Real.rpow_le_rpow
                (extUN_nonneg (subG G J) d q c C₄ b n _) (ih _) hq.le
          _ ≤ ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
                extUN G d q c C₄ b n (w :: v :: hist) ^ q := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
                Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _
              intro w hw
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
              exact ⟨(show G.Adj v w ∧ v ∈ J ∧ w ∈ J from hw.1).1, hw.2⟩

/-- `u^J_{x→y} ≤ u_{x→y}`: the dart values on `subG G J` are at most those on `G`. -/
lemma nlearly_extDart_subG_le (hc : 0 < c) (hq : 0 < q) (hC₄ : 0 ≤ C₄) (hb0 : ∀ x, 0 ≤ b x)
    (J : Finset V) (x y : V) :
    extDart (subG G J) d q c C₄ b x y ≤ extDart G d q c C₄ b x y := by
  unfold extDart extU
  exact nlearly_extUN_subG_le G d hc hq hC₄ hb0 J _ _

/-- **The graph replaced by the entire graph**: `0 ≤ a(J,x) ≤ h_x + Σ_{y∼x} f(y)`. -/
lemma nlearly_aBound_le (hc : 0 < c) (hq : 0 < q) (hC₄ : 0 ≤ C₄) {h : V → ℝ}
    (hh0 : ∀ x, 0 ≤ h x) (J : Finset V) (x : V) :
    0 ≤ aBound G d q c C₄ h J x ∧
      aBound G d q c C₄ h J x ≤ h x + ∑ y ∈ G.neighborFinset x, fPos G d q c C₄ h y := by
  unfold aBound
  refine ⟨add_nonneg (hh0 x) (Finset.sum_nonneg fun y _ => extDart_nonneg _ d q c C₄ h x y),
    add_le_add le_rfl ?_⟩
  calc ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ J), extDart (subG G J) d q c C₄ h x y
      ≤ ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ J), extDart G d q c C₄ h x y :=
        Finset.sum_le_sum fun y _ => nlearly_extDart_subG_le G d hc hq hC₄ hh0 J x y
    _ ≤ ∑ y ∈ G.neighborFinset x, extDart G d q c C₄ h x y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ => extDart_nonneg G d q c C₄ h x y
    _ ≤ ∑ y ∈ G.neighborFinset x, fPos G d q c C₄ h y :=
        Finset.sum_le_sum fun y hy =>
          extDart_le_fPos G d q c C₄ hh0 ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)

/-- **Neighbour shifts**: for `0 ≤ h ≤ F`,
`(h_x + Σ_{y∼x}F(y))² ≤ (2+4(d+1)²)F(x)² + 4(d+1)Σ_{y∼x}(F(x)−F(y))²`. -/
lemma nlearly_sq_le (hdeg : ∀ v, G.degree v ≤ d + 1) (F h : V → ℝ) (hh0 : ∀ x, 0 ≤ h x)
    (hhF : ∀ x, h x ≤ F x) (x : V) :
    (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 ≤
      (2 + 4 * ((d : ℝ) + 1) ^ 2) * F x ^ 2 +
        4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 := by
  set N := G.neighborFinset x with hNdef
  set n : ℝ := (N.card : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN : n ≤ (d : ℝ) + 1 := by
    rw [hndef, hNdef, SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg x
  set S := ∑ y ∈ N, F y with hS
  set Q := ∑ y ∈ N, F y ^ 2 with hQ
  set D := ∑ y ∈ N, (F x - F y) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hcs : S ^ 2 ≤ n * Q := sq_sum_le_card_mul_sum_sq
  have hshift : Q ≤ n * (2 * F x ^ 2) + 2 * D := by
    have : Q ≤ ∑ y ∈ N, (2 * F x ^ 2 + 2 * (F x - F y) ^ 2) :=
      Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (F x + (F x - F y)), sq_nonneg (F y)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
    exact this
  have h1 : (h x + S) ^ 2 ≤ 2 * h x ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (h x - S)]
  have h2 : h x ^ 2 ≤ F x ^ 2 := pow_le_pow_left₀ (hh0 x) (hhF x) 2
  have h3 : n * Q ≤ n * (n * (2 * F x ^ 2) + 2 * D) := mul_le_mul_of_nonneg_left hshift hn0
  have h4 : n * n ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) := mul_le_mul hN hN hn0 (by positivity)
  have h5 : n * n * F x ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * F x ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h6 : n * D ≤ ((d : ℝ) + 1) * D := mul_le_mul_of_nonneg_right hN hD0
  nlinarith

/-- The reveal law has total mass one: `Σ_J P(J_t = J) = Π_x (e^{−ρ_xt} + (1 − e^{−ρ_xt})) = 1`. -/
lemma nlearly_revealP_sum (ρ : V → ℝ) (t : ℝ) : ∑ J : Finset V, revealP ρ t J = 1 := by
  have e := Fintype.prod_add (fun x => Real.exp (-(ρ x * t))) (fun x => 1 - Real.exp (-(ρ x * t)))
  have h1 : ∀ x : V, Real.exp (-(ρ x * t)) + (1 - Real.exp (-(ρ x * t))) = 1 := fun x => by ring
  simp only [h1, Finset.prod_const_one] at e
  unfold revealP
  exact e.symm

/-- `Σ_{J ∋ x} P(J_t = J) ≤ 1` for `ρ ≥ 0`, `t ≥ 0`. -/
lemma nlearly_revealP_sum_mem_le {ρ : V → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J ≤ 1 := by
  rw [← nlearly_revealP_sum ρ t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun J _ _ => revealP_nonneg hρ ht J

/-- `Σ_x Σ_{y∼x} (F(x) − F(y))² = 2(d+1) 𝓔(F)` (`SCGen.energyP0_eq`). -/
lemma nlearly_sum_diff_sq (F : V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 = 2 * ((d : ℝ) + 1) * SCGen.energyP0 G d F := by
  rw [SCGen.energyP0_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (2 : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end nlearly_aux

/-- **[NL-EARLY] from [CYCLE] and POS-U** (positive.md §5, quoted in the module docstring).
`may_assume`: [CYCLE] (`PosCycleStmt`), POS-U (`PosUStmt`). -/
theorem nl_early_proof {d : ℕ} (hd : 2 ≤ d) (h_cycle : PosCycleStmt d) (h_U : PosUStmt d) :
    PosNLEarlyStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C5, hC5, H5⟩ := f5_proof hd (ext_sup_proof hd) q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C6, hC6, H6⟩ := h_cycle q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C1, hC1, H1⟩ := h_U
  have hq0 : 0 < q := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * C1 * C5 + 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; nlinarith
  obtain ⟨C7, hC7⟩ : ∃ C7 : ℝ, C7 = C6 + Real.sqrt C5 := ⟨_, rfl⟩
  have hC70 : 0 ≤ C7 := by rw [hC7]; positivity
  obtain ⟨CM, hCM⟩ : ∃ CM : ℝ, CM = (a + C1 * C6 / a) + 2 * (C1 * C7 / (2 * a)) ^ 2 := ⟨_, rfl⟩
  have hCM0 : 0 ≤ CM := by
    rw [hCM]
    have : 0 ≤ C1 * C6 / a := div_nonneg (mul_nonneg (by linarith) hC6) ha0.le
    positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 2 + 4 * ((d : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 8 * ((d : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  refine ⟨K1 + (K1 + K2) * C5 * CM, by positivity, fun V _ _ G _ hdeg h τ hh hτ => ?_⟩
  have hh0 : ∀ x, 0 ≤ h x := fun x => (hh x).1
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  set F := fPos G d q c C₄ h with hFdef
  have hhF : ∀ x, h x ≤ F x := fun x => b_le_fPos G d q c C₄ h x
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hh0 x).trans (hhF x)
  have hMdef : mPos G d q c C₄ h = ∑ v, h v * F v := rfl
  have hM0 : 0 ≤ mPos G d q c C₄ h := Finset.sum_nonneg fun x _ => mul_nonneg (hh0 x) (hF0 x)
  -- (F5)
  have hF5 := H5 V G hdeg h hh
  have hmf0 : 0 ≤ ∑ v, SCGen.degDefect G d v * F v ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (degDefect_nonneg G d hdeg v) (sq_nonneg _)
  have hf40 : 0 ≤ ∑ v, F v ^ 4 := Finset.sum_nonneg fun v _ => by positivity
  have hEf0 := energyP0_nonneg G d F
  have hEf : SCGen.energyP0 G d F ≤ C5 * mPos G d q c C₄ h := by linarith
  -- the M-bound (step (3) of `f3_core_proof`, at `b = h`)
  obtain ⟨-, hU, -, -, hinv, -, hform⟩ := H1 V G hdeg τ hτ
  have hpsd : ∀ g, 0 ≤ dotProduct g (posM G d τ *ᵥ g) := by
    intro g
    have h1 := (hform g).1
    have h0 := posQ_nonneg G d hdeg hτ0 g
    by_contra hneg; push Not at hneg
    have : C1 * dotProduct g (posM G d τ *ᵥ g) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, φ = posU G d τ *ᵥ h := ⟨_, rfl⟩
  have hMφ : posM G d τ *ᵥ φ = h := by rw [hφ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hMeq : mPos G d q c C₄ h = dotProduct φ (posM G d τ *ᵥ F) := by
    rw [dot_mulVec_symm _ (posM_symm G d τ), hMφ, hMdef, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ x, ∑ y, h x * posU G d τ x y * h y := ⟨_, rfl⟩
  have hφφ : dotProduct φ (posM G d τ *ᵥ φ) = A := by
    rw [hMφ, dotProduct_comm, hφ, dot_mulVec_eq₂, hA]
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hh0 x) (hU x y).1) (hh0 y)
  have hamgm := form_amgm (posM G d τ) (posM_symm G d τ) hpsd φ F ha0
  rw [← hMeq, hφφ] at hamgm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (∑ x, τ x ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hcyc := H6 V G hdeg τ hτ h hh
  rw [← ht, ← hA] at hcyc
  have hsplit : posQ G d τ F = SCGen.energyP0 G d F +
      ∑ v, SCGen.degDefect G d v * F v ^ 2 +
      ∑ x, SCPos0.posE' G d x * F x ^ 2 +
      ∑ x, τ x * F x ^ 2 := by
    unfold posQ
    rw [add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hτf : ∑ x, τ x * F x ^ 2 ≤ t * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ h)) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ τ (fun x => F x ^ 2)
    have h2 : Real.sqrt (∑ x, (F x ^ 2) ^ 2) ≤
        Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ h) := by
      rw [← Real.sqrt_mul hC5]
      refine Real.sqrt_le_sqrt ?_
      have : ∑ x, (F x ^ 2) ^ 2 = ∑ x, F x ^ 4 :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [this]; linarith
    rw [ht]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hfMf : dotProduct F (posM G d τ *ᵥ F) ≤
      C1 * (C5 * mPos G d q c C₄ h + C6 * A + C7 * (t * Real.sqrt (mPos G d q c C₄ h))) := by
    refine (hform _).2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hsplit]
    have hsM : 0 ≤ Real.sqrt (mPos G d q c C₄ h) := Real.sqrt_nonneg _
    have : C6 * (A + t * Real.sqrt (mPos G d q c C₄ h)) +
        t * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ h)) =
        C6 * A + C7 * (t * Real.sqrt (mPos G d q c C₄ h)) := by rw [hC7]; ring
    nlinarith
  have hstep3 := mbound_scalar hM0 hA0 ht0 (by linarith) hC5 hC6 hC70 ha hamgm hfMf
  rw [← hCM] at hstep3
  have htt : t ^ 2 = ∑ x, τ x ^ 2 := by
    rw [ht]; exact Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  -- `‖τ‖₂ √(C₅M) ≤ ‖τ‖₂² + C₅M`
  have hτf' : ∑ x, τ x * F x ^ 2 ≤ t ^ 2 + C5 * mPos G d q c C₄ h := by
    have hs5 := Real.sq_sqrt hC5
    have hsM := Real.sq_sqrt hM0
    have hs50 := Real.sqrt_nonneg C5
    have hsM0 := Real.sqrt_nonneg (mPos G d q c C₄ h)
    have : t * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ h)) ≤
        t ^ 2 + C5 * mPos G d q c C₄ h := by
      nlinarith [sq_nonneg (t - Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ h)),
        mul_nonneg hs50 hsM0]
    linarith
  -- the summed neighbour-shift bound
  have hD := nlearly_sum_diff_sq G d F
  have hshift : ∑ x, τ x * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 ≤
      K1 * ∑ x, τ x * F x ^ 2 + K2 * SCGen.energyP0 G d F := by
    have hpt : ∀ x, τ x * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 ≤
        K1 * (τ x * F x ^ 2) + 4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 := by
      intro x
      have hsq := nlearly_sq_le G d hdeg F h hh0 hhF x
      have hDx : 0 ≤ ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 :=
        Finset.sum_nonneg fun y _ => sq_nonneg _
      have hc4 : 0 ≤ 4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 := by
        positivity
      calc τ x * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2
          ≤ τ x * ((2 + 4 * ((d : ℝ) + 1) ^ 2) * F x ^ 2 +
              4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hτ0 x)
        _ = K1 * (τ x * F x ^ 2) + τ x *
              (4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2) := by
            rw [hK1]; ring
        _ ≤ K1 * (τ x * F x ^ 2) +
              4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (hτ x).2 hc4
            linarith
    calc ∑ x, τ x * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2
        ≤ ∑ x, (K1 * (τ x * F x ^ 2) +
            4 * ((d : ℝ) + 1) * ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = K1 * ∑ x, τ x * F x ^ 2 +
            4 * ((d : ℝ) + 1) * ∑ x, ∑ y ∈ G.neighborFinset x, (F x - F y) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = K1 * ∑ x, τ x * F x ^ 2 + K2 * SCGen.energyP0 G d F := by
          rw [hD, hK2]; ring
  -- the final constant
  have hfin : K1 * ∑ x, τ x * F x ^ 2 + K2 * SCGen.energyP0 G d F ≤
      (K1 + (K1 + K2) * C5 * CM) * (∑ x, τ x ^ 2 + ∑ x, ∑ y, h x * posU G d τ x y * h y) := by
    rw [← hA, ← htt]
    have e1 := mul_le_mul_of_nonneg_left hτf' hK10
    have e2 := mul_le_mul_of_nonneg_left hEf hK20
    have e3 : (K1 + K2) * (C5 * mPos G d q c C₄ h) ≤ (K1 + K2) * (C5 * (CM * (A + t ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC5) (by positivity)
    have e4 : 0 ≤ K1 * A := mul_nonneg hK10 hA0
    linarith [e1, e2, e3, e4]
  -- the integrand on `(0, 1]`
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (aInt G d q c C₄ h τ s) ≤
      ENNReal.ofReal ((K1 + (K1 + K2) * C5 * CM) *
        (∑ x, τ x ^ 2 + ∑ x, ∑ y, h x * posU G d τ x y * h y)) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hshift.trans hfin)
    unfold aInt
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hτ0 x)
    have hab := nlearly_aBound_le G d hc hq0 hC₄ hh0
    have hmass := nlearly_revealP_sum_mem_le hτ0 hs.1.le x
    calc ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP τ s J * aBound G d q c C₄ h J x ^ 2
        ≤ ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
            revealP τ s J * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 :=
          Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hab J x).1 (hab J x).2 2) (revealP_nonneg hτ0 hs.1.le J)
      _ = (∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP τ s J) *
            (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ 1 * (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 :=
          mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = (h x + ∑ y ∈ G.neighborFinset x, F y) ^ 2 := one_mul _
  calc ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (aInt G d q c C₄ h τ s)
      ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((K1 + (K1 + K2) * C5 * CM) *
          (∑ x, τ x ^ 2 + ∑ x, ∑ y, h x * posU G d τ x y * h y)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal ((K1 + (K1 + K2) * C5 * CM) *
          (∑ x, τ x ^ 2 + ∑ x, ∑ y, h x * posU G d τ x y * h y)) := by
        rw [setLIntegral_const, Real.volume_Ioc]; simp

end CritFPTAS.SCPositive
