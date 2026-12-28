import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `o4_khas` (node file, sorry-free)

Frozen statement: `CritFPTAS.SCObs.o4_khas : O4KhasStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:66`;
proposition `O4KhasStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:245`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.o4_khas.
May assume: none.

**Source** (observations.md §2): "Under the stopped bare walk the sum of `w` has a bounded small
exponential moment by the restart argument and the hypothesis on `Gw`."

**Proof** (Khas'minskii's lemma on the `d`-ary tree of words; the induction of
`CriticalCounting.Walks.Prop31.Geom.expMoment_le`, `Walks/Prop31/Geom/Restart.lean:162`, transported
to the uniform walk on `List (Fin d)`). For a node `γ` and a horizon `L` write
* `E(γ, L) = Σ_{|f| = L} d^{-L} exp(s Σ_{m<L} g(γ ++ f↾m))` (`o4_khas_E`), the exponential moment
  of the charge collected along the next `L` nodes from `γ` (the node `γ` included), and
* `R(γ, L) = Σ_{n<L} Σ_{|f| = n} d^{-n} g(γ ++ f)` (`o4_khas_R`), the expected remaining charge.

Splitting off the first letter (`Fin.consEquiv`) gives the one-step recursions
`E(γ, L+1) = e^{s g(γ)} · d⁻¹ Σ_k E(γk, L)` and `R(γ, L+1) = g(γ) + d⁻¹ Σ_k R(γk, L)`.
With `a = 2es`, the invariant `E(γ, L) ≤ 1 + a R(γ, L)` holds for all `γ` by induction on `L`:
`L = 0` is `1 ≤ 1`; for the step put `c = g(γ) ≥ 0`, `F = d⁻¹ Σ_k R(γk, L) ≥ 0`, so that
`c + F = R(γ, L+1) ≤ C₀` and `a(c + F) ≤ aC₀ ≤ 1`; then
`E(γ, L+1) ≤ e^{sc}(1 + aF) ≤ (1 + esc)(1 + aF) ≤ 1 + a(c + F)`, using `e^y ≤ 1 + ey` on
`[0, 1]` (`sc ≤ 1/(2e)`) and `(esc)(aF) ≤ esc` (`aF ≤ 1`). At the root `γ = []` this gives
`E([], L) ≤ 1 + aC₀ ≤ 2 ≤ 2e`. (The invariant is the hint's `e^{sg(γ)}(1 + a(m_L(γ) − g(γ)))`
after one more application of the scalar step; the plain form `1 + aR` suffices here.)

Main theorem `CritFPTAS.SCObs.N.o4_khas` (§11.2 convention); `N.o4_khas_proof` is the same theorem
under the name requested by the prover task. Both have the type `O4KhasStmt`.

Reuse (exact names): the induction and the scalar step of
`CriticalCounting.Walks.Prop31.Geom.expMoment_le` (its private helpers `exp_le_one_add` and
`scalar_step`, `Restart.lean:143,151`, are copied/adapted as `o4_khas_exp_le`, `o4_khas_scalar`);
the `Fin.consEquiv` splitting pattern of `CritFPTAS.list_prod_ofFn_sum` (`AHHit.lean:445`); Mathlib
`Fin.consEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`, `List.ofFn_succ`, `List.take_succ_cons`,
`Finset.sum_range_succ'`, `Finset.sum_comm`, `Real.add_one_le_exp`, `Real.exp_add`,
`Real.exp_le_exp`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset

/-! ### Words: splitting off the first letter -/

/-- `ofFn` of a `Fin.cons` tuple. -/
theorem o4_khas_ofFn_cons {d n : ℕ} (k : Fin d) (t : Fin n → Fin d) :
    List.ofFn (Fin.cons k t : Fin (n + 1) → Fin d) = k :: List.ofFn t := by
  rw [List.ofFn_succ]
  simp

/-- Sums over words of length `n + 1` split off the first letter. -/
theorem o4_khas_sum_succ {d n : ℕ} (Φ : (Fin (n + 1) → Fin d) → ℝ) :
    ∑ f : Fin (n + 1) → Fin d, Φ f = ∑ k : Fin d, ∑ t : Fin n → Fin d, Φ (Fin.cons k t) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### The exponential moment and the expected remaining charge from a node -/

/-- The exponential moment `E(γ, L) = Σ_{|f| = L} d^{-L} exp(s Σ_{m<L} g(γ ++ f↾m))` of the charge
collected at the next `L` nodes from `γ` (the node `γ` included), uniform walk on the `d`-ary tree. -/
def o4_khas_E {d : ℕ} (g : List (Fin d) → ℝ) (s : ℝ) (γ : List (Fin d)) (L : ℕ) : ℝ :=
  ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
    Real.exp (s * ∑ m ∈ range L, g (γ ++ (List.ofFn f).take m))

/-- The expected remaining charge `R(γ, L) = Σ_{n<L} Σ_{|f| = n} d^{-n} g(γ ++ f)` from `γ` (the
node included) at horizon `L`: the left side of the hypothesis of `O4KhasStmt`. -/
def o4_khas_R {d : ℕ} (g : List (Fin d) → ℝ) (γ : List (Fin d)) (L : ℕ) : ℝ :=
  ∑ n ∈ range L, ∑ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * g (γ ++ List.ofFn f)

theorem o4_khas_E_zero {d : ℕ} (g : List (Fin d) → ℝ) (s : ℝ) (γ : List (Fin d)) :
    o4_khas_E g s γ 0 = 1 := by
  simp [o4_khas_E]

theorem o4_khas_R_zero {d : ℕ} (g : List (Fin d) → ℝ) (γ : List (Fin d)) :
    o4_khas_R g γ 0 = 0 := by
  simp [o4_khas_R]

theorem o4_khas_R_nonneg {d : ℕ} {g : List (Fin d) → ℝ} (hg : ∀ γ, 0 ≤ g γ)
    (γ : List (Fin d)) (L : ℕ) : 0 ≤ o4_khas_R g γ L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (hg _)

/-- One-step recursion of the exponential moment: `E(γ, L+1) = e^{s g(γ)} · d⁻¹ Σ_k E(γk, L)`. -/
theorem o4_khas_E_succ {d : ℕ} (g : List (Fin d) → ℝ) (s : ℝ) (γ : List (Fin d)) (L : ℕ) :
    o4_khas_E g s γ (L + 1) =
      Real.exp (s * g γ) * ((d : ℝ)⁻¹ * ∑ k : Fin d, o4_khas_E g s (γ ++ [k]) L) := by
  unfold o4_khas_E
  rw [o4_khas_sum_succ, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [o4_khas_ofFn_cons, Finset.sum_range_succ' (M := ℝ)]
  have hcons : ∀ m, γ ++ (k :: List.ofFn t).take (m + 1) = (γ ++ [k]) ++ (List.ofFn t).take m := by
    intro m
    simp
  simp only [hcons, List.take_zero, List.append_nil]
  rw [mul_add, Real.exp_add, pow_succ]
  ring

/-- One-step recursion of the remaining charge: `R(γ, L+1) = g(γ) + d⁻¹ Σ_k R(γk, L)`. -/
theorem o4_khas_R_succ {d : ℕ} (g : List (Fin d) → ℝ) (γ : List (Fin d)) (L : ℕ) :
    o4_khas_R g γ (L + 1) = g γ + (d : ℝ)⁻¹ * ∑ k : Fin d, o4_khas_R g (γ ++ [k]) L := by
  unfold o4_khas_R
  rw [Finset.sum_range_succ' (M := ℝ)]
  have h0 : ∑ f : Fin 0 → Fin d, ((d : ℝ)⁻¹) ^ 0 * g (γ ++ List.ofFn f) = g γ := by
    simp
  have h1 : ∀ n : ℕ, ∑ f : Fin (n + 1) → Fin d, ((d : ℝ)⁻¹) ^ (n + 1) * g (γ ++ List.ofFn f) =
      (d : ℝ)⁻¹ * ∑ k : Fin d, ∑ t : Fin n → Fin d,
        ((d : ℝ)⁻¹) ^ n * g ((γ ++ [k]) ++ List.ofFn t) := by
    intro n
    rw [o4_khas_sum_succ, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [o4_khas_ofFn_cons, pow_succ, List.append_assoc, List.singleton_append]
    ring
  rw [h0]
  simp only [h1]
  rw [← mul_sum, Finset.sum_comm]
  ring

/-! ### The scalar step -/

/-- `e^x ≤ 1 + e·x` on `[0, 1]` (copy of the private `exp_le_one_add`, `Restart.lean:143`). -/
theorem o4_khas_exp_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + Real.exp 1 * x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : (1 - x) * Real.exp x ≤ 1 := by nlinarith [Real.exp_pos x]
  have h4 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 hx1
  nlinarith

/-- The scalar inequality of one step (adapted from the private `scalar_step`,
`Restart.lean:151`): for `s, c, F ≥ 0` with `2es(c + F) ≤ 1`,
`e^{sc}(1 + 2esF) ≤ 1 + 2es(c + F)`. -/
theorem o4_khas_scalar {s c F : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (h : 2 * Real.exp 1 * s * (c + F) ≤ 1) :
    Real.exp (s * c) * (1 + 2 * Real.exp 1 * s * F) ≤ 1 + 2 * Real.exp 1 * s * (c + F) := by
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsc0 : 0 ≤ s * c := mul_nonneg hs hc
  have hsF0 : 0 ≤ s * F := mul_nonneg hs hF
  have hX0 : 0 ≤ Real.exp 1 * (s * c) := mul_nonneg he0.le hsc0
  have hY0 : 0 ≤ Real.exp 1 * (s * F) := mul_nonneg he0.le hsF0
  have hsplit : 2 * Real.exp 1 * s * (c + F) =
      2 * (Real.exp 1 * (s * c)) + 2 * (Real.exp 1 * (s * F)) := by ring
  have hX1 : 2 * (Real.exp 1 * (s * c)) ≤ 1 := by linarith
  have hY1 : 2 * Real.exp 1 * s * F ≤ 1 := by
    have : 2 * Real.exp 1 * s * F = 2 * (Real.exp 1 * (s * F)) := by ring
    linarith
  have hsc1 : s * c ≤ 1 := by nlinarith
  have he := o4_khas_exp_le hsc0 hsc1
  have hY0' : 0 ≤ 1 + 2 * Real.exp 1 * s * F := by
    have : 2 * Real.exp 1 * s * F = 2 * (Real.exp 1 * (s * F)) := by ring
    linarith
  calc Real.exp (s * c) * (1 + 2 * Real.exp 1 * s * F)
      ≤ (1 + Real.exp 1 * (s * c)) * (1 + 2 * Real.exp 1 * s * F) :=
        mul_le_mul_of_nonneg_right he hY0'
    _ ≤ 1 + 2 * Real.exp 1 * s * (c + F) := by
        have hXY : Real.exp 1 * (s * c) * (2 * Real.exp 1 * s * F) ≤ Real.exp 1 * (s * c) :=
          mul_le_of_le_one_right hX0 hY1
        nlinarith

/-! ### The invariant (Khas'minskii) -/

/-- **The invariant** `E(γ, L) ≤ 1 + 2es·R(γ, L)` for every node `γ` and horizon `L`, if the
expected remaining charge is at most `C₀` from every node at every horizon and `2esC₀ ≤ 1`. -/
theorem o4_khas_inv {d : ℕ} (hd : 1 ≤ d) {g : List (Fin d) → ℝ} (hg : ∀ γ, 0 ≤ g γ)
    {C₀ s : ℝ} (hs : 0 ≤ s) (hC : 2 * Real.exp 1 * s * C₀ ≤ 1)
    (hR : ∀ γ L, o4_khas_R g γ L ≤ C₀) :
    ∀ (L : ℕ) (γ : List (Fin d)), o4_khas_E g s γ L ≤ 1 + 2 * Real.exp 1 * s * o4_khas_R g γ L := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha0 : 0 ≤ 2 * Real.exp 1 * s := by positivity
  intro L
  induction L with
  | zero =>
    intro γ
    rw [o4_khas_E_zero, o4_khas_R_zero]
    simp
  | succ L ih =>
    intro γ
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (d : ℝ)⁻¹ * ∑ k : Fin d, o4_khas_R g (γ ++ [k]) L := ⟨_, rfl⟩
    have hF0 : 0 ≤ F := by
      rw [hF]
      exact mul_nonneg (inv_nonneg.2 hd0.le) (sum_nonneg fun k _ => o4_khas_R_nonneg hg _ _)
    have hRs : o4_khas_R g γ (L + 1) = g γ + F := by rw [o4_khas_R_succ, hF]
    have hE1 : o4_khas_E g s γ (L + 1) ≤
        Real.exp (s * g γ) * (1 + 2 * Real.exp 1 * s * F) := by
      rw [o4_khas_E_succ]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc (d : ℝ)⁻¹ * ∑ k : Fin d, o4_khas_E g s (γ ++ [k]) L
          ≤ (d : ℝ)⁻¹ * ∑ k : Fin d, (1 + 2 * Real.exp 1 * s * o4_khas_R g (γ ++ [k]) L) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ih _) (inv_nonneg.2 hd0.le)
        _ = (d : ℝ)⁻¹ * d + 2 * Real.exp 1 * s * F := by
            rw [hF, sum_add_distrib, ← mul_sum]
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            ring
        _ = 1 + 2 * Real.exp 1 * s * F := by rw [inv_mul_cancel₀ hd0.ne']
    have hsum : 2 * Real.exp 1 * s * (g γ + F) ≤ 1 := by
      rw [← hRs]
      exact (mul_le_mul_of_nonneg_left (hR γ (L + 1)) ha0).trans hC
    have hstep := o4_khas_scalar hs (hg γ) hF0 hsum
    rw [hRs]
    exact hE1.trans hstep

/-! ### The node -/

/-- **O4-KHAS** (observations.md §2: "Under the stopped bare walk the sum of `w` has a bounded
small exponential moment by the restart argument and the hypothesis on `Gw`"). -/
theorem o4_khas : O4KhasStmt := by
  intro d hd g C₀ s hg hs hC hR L
  have hR' : ∀ γ L, o4_khas_R g γ L ≤ C₀ := fun γ L => hR γ L
  have hinv := o4_khas_inv hd hg hs hC hR' L []
  have hE : o4_khas_E g s [] L = ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
      Real.exp (s * ∑ m ∈ range L, g ((List.ofFn f).take m)) := by
    simp only [o4_khas_E, List.nil_append]
  rw [← hE]
  have ha0 : 0 ≤ 2 * Real.exp 1 * s := by positivity
  have hRC : 2 * Real.exp 1 * s * o4_khas_R g [] L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hR' [] L) ha0).trans hC
  have he2 : 2 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

/-- The same theorem under the name requested by the prover task. -/
theorem o4_khas_proof : O4KhasStmt := o4_khas

end CritFPTAS.SCObs.N
