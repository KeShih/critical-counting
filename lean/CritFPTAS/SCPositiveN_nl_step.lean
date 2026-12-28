import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_nl_red

/-!
# SC-POSITIVE node `[NL-STEP]` from `[ROOT-GEN]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table §14.1, hint §14.2).
Proves

`nl_step_proof (hd : 2 ≤ d) (h_root_gen : PosRootGenStmt d) : PosNLStepStmt d`

(the implication from the frozen statement `PosRootGenStmt` of `SCPositiveSplit.lean:151`, listed
in `may_assume`, to the frozen statement `PosNLStepStmt` of `SCPositiveStmts.lean:429`).
AI work, not human-reviewed.

Source (positive.md §5): "Under any further feasible conditioning on fixed spins, compare the
available-site probabilities in these two laws. Each directed update under `ν` has the usual child
factors, with the parent activity multiplied by a factor between `e^{−h_x}` and `e^{h_x}`. Indeed,
with the parent `x` vacant, first factor the probability of all neighbors vacant in the tilted law by
the ordered rule. On that restricted law one must additionally multiply by the expectation of
`exp(B(x=1)−B(x=0))`. … Thus (F4) applies throughout. … the conditional Bernoulli relative entropy in
either direction is at most `C` times the squared angle change … For a remaining vertex `x` the angle
change is bounded by `a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}u^{J_t}_{x→y})`."

## Proof

Fix `J ∋ x` and a feasible `σ` (`μ σ > 0`, `μ = hcMu G λ`, `ν = tilt μ B = e^Bμ/Z`). Put
`σ₀ = zeroOut J σ` (the spins of `σ` off `J`, vacant on `J`; feasible by `hcWeight_pos_of_le`).

1. **Fiber sums.** For a weight `w` and `T ⊆ J` let `Z_w(T) = Σ_{τ = σ₀ off T} w(τ)` and
   `Z¹_w(T,v)` the same sum restricted to `τ_v = 1`, so the conditional occupancy given the spins
   off `T` is `condOcc w T v σ₀ = Z¹/Z` (`nlstep_condOcc_eq`). Then `Z(T) = Z(T−v) + Z¹(T,v)`
   (`nlstep_Z_split`), `1 − condOcc = Z(T−v)/Z(T)` (`nlstep_one_sub`), and **the ordered rule**:
   along the ordered-deletion children the vacancy product telescopes,
   `Π_k (1 − condOcc(T_k,u_k)) = Z((T−v) ∖ {u_k})/Z(T−v)` (`nlstep_kids_prod`). Hence if
   `Z¹(T,v) = a · Z((T−v) ∖ N(v))` the occupancy is `aR/(1+aR)` with `R` the vacancy product
   (`nlstep_rec`): the `IsRecFam` recursion.
2. **The parent factor.** Occupied configurations with positive weight have all neighbours vacant,
   so `Z¹(T,v) = Σ_{τ' = σ₀ off (T−v)∖N(v)} w(τ'^{v←1})` (`nlstep_Z1_eq_sum`, a bijection). For
   `μ`: `μ(τ'^{v←1}) = λ'_v μ(τ')` with `λ'_v = λ_v` if `v` has no occupied neighbour off `J` in
   `σ` and `0` otherwise ("A forced spin has no discrepancy"; `nlstep_hcMu_update`), so the
   `μ`-conditional occupancies are the recursion family with activities `λ'` and `θ = 0`. For `ν`:
   `ν(τ'^{v←1}) = λ'_v μ(τ') e^{B(τ'^{v←1})}/Z_B` and `|B(τ'^{v←1}) − B(τ')| ≤ h_v` on feasible
   flips, so `Z¹_ν(T,v) = λ'_v e^{θ_T(v)} Z_ν((T−v)∖N(v))` with
   `θ_T(v) = log(Z¹_ν/(λ'_v Z_ν)) ∈ [−h_v, h_v]` (`nlstep_tilt_bounds`).
3. **[ROOT-GEN]** on the graph `G' = subG G J` (degree `≤ d+1`), `S = J`, the canonical slot order,
   activities `λ'` (in `[0, λ_c]`), `b = h`: the angle change at `x` is at most
   `C_R (h_x + Σ_{y∼x, y∈J} u^{G'}_{x→y}) = C_R aBound`.
4. **KL.** `bernKL p p' ≤ (p−p')²/(p'(1−p'))` (`nlstep_bernKL_le`, `log z ≤ z − 1`);
   `(p−p')² ≤ 2(p+p')(angY p' − angY p)²` (`nlstep_sq_le`, `p = tanh²(angY p)`, `tanh`
   `1`-Lipschitz); `p' ≤ p̄ = pbarPos d < 1` (`nlstep_recFam_le_pbar`); `p ≤ K p'` with
   `K = e/(1−p̄)^{d+2}` (activities differ by `e^{±h}`, `h ≤ 1`, at most `d+1` children each with
   vacancy `≥ 1−p̄`); if `λ'_x = 0` then `p = p' = 0` and `bernKL 0 0 = 0`.
   Constant: `C = 2(K+1)C_R²/(1−p̄)`.

Reused (exact names): `SCProb.hcMu`, `SCProb.hcWeight`, `SCProb.tilt`, `SCProb.flipAt`,
`SCProb.occSet`, `CritFPTAS.IsIndep`, `SCProb.N.hbRes_hcMu_occSet_update_true`,
`SCProb.N.hbRes_hcMu_isIndep_insert` (root, `snprobN_hbRes_hcMu`); `SCGen.kids`, `SCGen.mem_kids`, `SCGen.kids_root_mem`,
`SCGen.length_kids`, `SCGen.IsSlotOrder`, `SCGen.isSlotOrder_canon` (`SCGenOrdPath`, root);
`CritFPTAS.cs_v_eq` (`CritSSM`), `CritFPTAS.am_tanh_lip` (`AngularMax`); `recProd`, `IsRecFam`,
`fiberOff`, `PosRootGenStmt` (`SCPositiveSplit`); `condOcc`, `bernKL`, `aBound`, `subG`,
`IsFlipBound`, `pbarPos`, `IsSubcrit` (`SCPositiveDefs`); `hcMu_nonneg`, `pbarPos_nonneg`,
`pbarPos_lt_one` (`SCPositiveBasic`); `hcWeight_pos_of_le`, `zeroOut`,
`zeroOut_le` (`SCPositiveN_nl_red`, round-0 proof file). Prefixed copies of `rg_child`,
`rg_recFam_range` (`SCPositiveN_root_gen.lean`, a parallel round-1 file that may not be imported):
`nlstep_child`, `nlstep_recFam_range`. Mathlib `Finset.sum_bij_ne_zero`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.filter_congr`, `Finset.length_toList`,
`SimpleGraph.card_neighborFinset_eq_degree`, `Real.log_le_sub_one_of_pos`, `Real.exp_log`,
`Real.le_log_iff_exp_le`, `Real.log_le_iff_le_exp`, `Function.update_idem`,
`Function.update_eq_self_iff`, `pow_le_pow_left₀`, `pow_le_pow_of_le_one`,
`div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`. All helper names carry the prefix
`nlstep` (the assembly imports all proof files together).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

/-! ## 1. Fiber sums and the ordered rule -/

section nlstep_fiber

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `Z_w(T) = Σ_{τ = σ₀ off T} w(τ)`. -/
def nlstepZ (w : (V → Bool) → ℝ) (σ₀ : V → Bool) (T : Finset V) : ℝ :=
  ∑ τ ∈ fiberOff T σ₀, w τ

/-- `Z¹_w(T, v) = Σ_{τ = σ₀ off T, τ_v = 1} w(τ)` (the numerator of `condOcc`). -/
def nlstepZ1 (w : (V → Bool) → ℝ) (σ₀ : V → Bool) (T : Finset V) (v : V) : ℝ :=
  ∑ τ ∈ univ.filter (fun τ : V → Bool => (∀ y, y ∉ T → τ y = σ₀ y) ∧ τ v = true), w τ

lemma nlstep_condOcc_eq (w : (V → Bool) → ℝ) (σ₀ : V → Bool) (T : Finset V) (v : V) :
    condOcc w T v σ₀ = nlstepZ1 w σ₀ T v / nlstepZ w σ₀ T := rfl

/-- `Z(T) = Z(T − v) + Z¹(T, v)` when `σ₀` is vacant at `v`. -/
lemma nlstep_Z_split (w : (V → Bool) → ℝ) (σ₀ : V → Bool) (T : Finset V) {v : V}
    (hv : σ₀ v = false) :
    nlstepZ w σ₀ T = nlstepZ w σ₀ (T.erase v) + nlstepZ1 w σ₀ T v := by
  have e1 : (fiberOff T σ₀).filter (fun τ => ¬ τ v = true) = fiberOff (T.erase v) σ₀ := by
    ext τ
    simp only [fiberOff, mem_filter, mem_univ, true_and, mem_erase, ne_eq, not_and]
    constructor
    · rintro ⟨h1, h2⟩ y hy
      by_cases hyv : y = v
      · subst hyv; simpa [hv] using h2
      · exact h1 y (fun hyT => hy hyv hyT)
    · intro h
      refine ⟨fun y hy => h y (fun _ hyT => hy hyT), ?_⟩
      rw [h v (fun h' => absurd rfl h'), hv]
      simp
  have e2 : (fiberOff T σ₀).filter (fun τ => τ v = true) =
      univ.filter (fun τ : V → Bool => (∀ y, y ∉ T → τ y = σ₀ y) ∧ τ v = true) := by
    ext τ
    simp [fiberOff]
  unfold nlstepZ nlstepZ1
  rw [← Finset.sum_filter_add_sum_filter_not (fiberOff T σ₀) (fun τ => τ v = true), e1, e2]
  ring

lemma nlstep_Z_pos {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) {σ₀ : V → Bool} (h0 : 0 < w σ₀)
    (T : Finset V) : 0 < nlstepZ w σ₀ T :=
  lt_of_lt_of_le h0 (single_le_sum (fun τ _ => hw τ) (by simp [fiberOff]))

lemma nlstep_Z1_nonneg {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) (σ₀ : V → Bool)
    (T : Finset V) (v : V) : 0 ≤ nlstepZ1 w σ₀ T v :=
  sum_nonneg fun τ _ => hw τ

/-- `1 − condOcc(T, v) = Z(T − v)/Z(T)`. -/
lemma nlstep_one_sub {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) {σ₀ : V → Bool} (h0 : 0 < w σ₀)
    (T : Finset V) {v : V} (hv : σ₀ v = false) :
    1 - condOcc w T v σ₀ = nlstepZ w σ₀ (T.erase v) / nlstepZ w σ₀ T := by
  have hZ := nlstep_Z_pos hw h0 T
  have hs := nlstep_Z_split w σ₀ T hv
  rw [nlstep_condOcc_eq, eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  linarith

/-- **The ordered rule**: along the ordered-deletion children the vacancy product telescopes. -/
lemma nlstep_kids_prod {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) {σ₀ : V → Bool}
    (h0 : 0 < w σ₀) (l : List V) :
    ∀ R : Finset V, (∀ u ∈ l, σ₀ u = false) →
      ((SCGen.kids R l).map (fun p => 1 - condOcc w p.1 p.2 σ₀)).prod =
        nlstepZ w σ₀ (R \ l.toFinset) / nlstepZ w σ₀ R := by
  induction l with
  | nil =>
    intro R _
    simp [SCGen.kids, div_self (nlstep_Z_pos hw h0 R).ne']
  | cons u l ih =>
    intro R hl
    have ih' := ih (R.erase u) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [SCGen.kids, List.map_cons, List.prod_cons]
    rw [ih', nlstep_one_sub hw h0 R (hl u (by simp))]
    have e : (R.erase u) \ l.toFinset = R \ (u :: l).toFinset := by
      ext y
      simp only [mem_sdiff, mem_erase, List.mem_toFinset, List.mem_cons]
      tauto
    rw [e]
    have h1 := (nlstep_Z_pos hw h0 (R.erase u)).ne'
    have h2 := (nlstep_Z_pos hw h0 R).ne'
    field_simp

/-- **The recursion** (vacancy form of the ordered rule): if `Z¹(T,v) = a Z((T − v) ∖ N(v))`, the
conditional occupancy is `aR/(1 + aR)` with `R` the vacancy product of the children. -/
lemma nlstep_rec {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) {σ₀ : V → Bool} (h0 : 0 < w σ₀)
    {ord : Finset V → V → List V} {T : Finset V} {v : V} (hσv : σ₀ v = false)
    (hl : ∀ u ∈ ord T v, σ₀ u = false) {a : ℝ} (ha : 0 ≤ a)
    (hZ1 : nlstepZ1 w σ₀ T v = a * nlstepZ w σ₀ ((T.erase v) \ (ord T v).toFinset)) :
    condOcc w T v σ₀ = a * recProd ord (fun T v => condOcc w T v σ₀) T v /
      (1 + a * recProd ord (fun T v => condOcc w T v σ₀) T v) := by
  have hR : recProd ord (fun T v => condOcc w T v σ₀) T v =
      nlstepZ w σ₀ ((T.erase v) \ (ord T v).toFinset) / nlstepZ w σ₀ (T.erase v) :=
    nlstep_kids_prod hw h0 (ord T v) (T.erase v) hl
  have hA := nlstep_Z_pos hw h0 (T.erase v)
  have hD := nlstep_Z_pos hw h0 ((T.erase v) \ (ord T v).toFinset)
  rw [hR, nlstep_condOcc_eq, nlstep_Z_split w σ₀ T hσv, hZ1]
  have h1 : nlstepZ w σ₀ (T.erase v) + a * nlstepZ w σ₀ ((T.erase v) \ (ord T v).toFinset) ≠ 0 := by
    have := mul_nonneg ha hD.le; linarith
  have h2 : 1 + a * (nlstepZ w σ₀ ((T.erase v) \ (ord T v).toFinset) /
      nlstepZ w σ₀ (T.erase v)) ≠ 0 := by
    have := mul_nonneg ha (div_nonneg hD.le hA.le); linarith
  field_simp

/-- **The parent factor as a bijection**: occupied configurations of positive weight have all
neighbours vacant, so `Z¹(T, v) = Σ_{τ' = σ₀ off (T−v)∖N} w(τ'^{v←1})` for any set `N` of
neighbours of `v` vacant in `σ₀`. -/
lemma nlstep_Z1_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj] {w : (V → Bool) → ℝ}
    (hw : ∀ τ, w τ ≠ 0 → ∀ y z, G.Adj y z → τ y = true → τ z = false)
    {σ₀ : V → Bool} {T N : Finset V} {v : V} (hvT : v ∈ T) (hσv : σ₀ v = false)
    (hN : ∀ y ∈ N, G.Adj v y ∧ σ₀ y = false) :
    nlstepZ1 w σ₀ T v =
      ∑ τ ∈ fiberOff ((T.erase v) \ N) σ₀, w (Function.update τ v true) := by
  have hfv : ∀ τ ∈ fiberOff ((T.erase v) \ N) σ₀, τ v = false := by
    intro τ hτ
    simp only [fiberOff, mem_filter, mem_univ, true_and] at hτ
    rw [hτ v (by simp), hσv]
  symm
  unfold nlstepZ1
  refine Finset.sum_bij_ne_zero (fun τ _ _ => Function.update τ v true) ?_ ?_ ?_ ?_
  · intro τ hτ _
    simp only [fiberOff, mem_filter, mem_univ, true_and] at hτ ⊢
    refine ⟨fun y hy => ?_, by simp⟩
    have hyv : y ≠ v := fun h => hy (h ▸ hvT)
    rw [Function.update_of_ne hyv]
    exact hτ y (fun h => hy (mem_erase.1 (mem_sdiff.1 h).1).2)
  · intro τ₁ h₁ _ τ₂ h₂ _ heq
    have hv1 := hfv τ₁ h₁
    have hv2 := hfv τ₂ h₂
    funext y
    by_cases hy : y = v
    · subst hy; rw [hv1, hv2]
    · have := congrFun heq y
      simpa [Function.update_of_ne hy] using this
  · intro τ hτ hne
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨hτ1, hτ2⟩ := hτ
    have hback : Function.update (Function.update τ v false) v true = τ := by
      rw [Function.update_idem]; exact Function.update_eq_self_iff.2 hτ2.symm
    refine ⟨Function.update τ v false, ?_, ?_, hback⟩
    · simp only [fiberOff, mem_filter, mem_univ, true_and]
      intro y hy
      by_cases hyv : y = v
      · subst hyv; simp [hσv]
      · rw [Function.update_of_ne hyv]
        by_cases hyT : y ∈ T
        · have hyN : y ∈ N := by
            by_contra hyN
            exact hy (mem_sdiff.2 ⟨mem_erase.2 ⟨hyv, hyT⟩, hyN⟩)
          obtain ⟨hadj, hσy⟩ := hN y hyN
          rw [hw τ hne v y hadj hτ2, hσy]
        · exact hτ1 y hyT
    · rw [hback]; exact hne
  · intro τ _ _; rfl

end nlstep_fiber

/-! ## 2. The hard-core parent factor and the tilted parent factor -/

section nlstep_hc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The activities `λ'` of the conditioned law on `J`: `λ_v` if `v` has no occupied neighbour off
`J` in `σ`, else `0` ("A forced spin has no discrepancy"). -/
def nlstepAct (lam : V → ℝ) (J : Finset V) (σ : V → Bool) (v : V) : ℝ :=
  if (∀ y, G.Adj v y → y ∉ J → σ y = false) then lam v else 0

lemma nlstep_zeroOut_mem {J : Finset V} {σ : V → Bool} {v : V} (hv : v ∈ J) :
    zeroOut J σ v = false := by
  unfold zeroOut; simp [hv]

/-- Feasible configurations have no two adjacent occupied sites. -/
lemma nlstep_hcMu_indep {lam : V → ℝ} (τ : V → Bool) (h : SCProb.hcMu G lam τ ≠ 0) :
    ∀ y z, G.Adj y z → τ y = true → τ z = false := by
  intro y z hadj hy
  have hW : SCProb.hcWeight G lam τ ≠ 0 := by
    intro h0; apply h; unfold SCProb.hcMu; rw [h0, zero_div]
  unfold SCProb.hcWeight at hW
  split_ifs at hW with hI
  · by_contra hz
    have hz' : τ z = true := by simpa using hz
    exact hI y (by simp [SCProb.occSet, hy]) z (by simp [SCProb.occSet, hz']) hadj
  · exact absurd rfl hW

lemma nlstep_tilt_ne {lam : V → ℝ} (B : (V → Bool) → ℝ) (τ : V → Bool)
    (h : SCProb.tilt (SCProb.hcMu G lam) B τ ≠ 0) : SCProb.hcMu G lam τ ≠ 0 := by
  intro h0; apply h; unfold SCProb.tilt; rw [h0]; simp

lemma nlstep_hcWeight_pos {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {τ : V → Bool}
    (h : 0 < SCProb.hcMu G lam τ) : 0 < SCProb.hcWeight G lam τ := by
  unfold SCProb.hcMu at h
  have hZ : 0 ≤ ∑ τ, SCProb.hcWeight G lam τ := Finset.sum_nonneg fun τ _ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun x _ => hlam x
    · exact le_rfl
  by_contra hn; push Not at hn
  have : SCProb.hcWeight G lam τ / ∑ τ, SCProb.hcWeight G lam τ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hn hZ
  linarith

lemma nlstep_hcMu_pos {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {τ : V → Bool}
    (h : 0 < SCProb.hcWeight G lam τ) : 0 < SCProb.hcMu G lam τ := by
  unfold SCProb.hcMu
  refine div_pos h (lt_of_lt_of_le h (single_le_sum (fun τ _ => ?_) (mem_univ τ)))
  unfold SCProb.hcWeight; split_ifs
  · exact Finset.prod_nonneg fun x _ => hlam x
  · exact le_rfl

/-- Occupying a vacant site with all neighbours vacant multiplies the weight by `λ_v`. -/
lemma nlstep_hcWeight_update (lam : V → ℝ) {τ : V → Bool} {v : V} (hτv : τ v = false) :
    SCProb.hcWeight G lam (Function.update τ v true) =
      (if ∀ y, G.Adj v y → τ y = false then lam v else 0) * SCProb.hcWeight G lam τ := by
  have hocc := SCProb.N.hbRes_hcMu_occSet_update_true τ v
  have hvS : v ∉ SCProb.occSet τ := by simp [SCProb.occSet, hτv]
  have hiff := SCProb.N.hbRes_hcMu_isIndep_insert G v (SCProb.occSet τ)
  unfold SCProb.hcWeight
  rw [hocc]
  by_cases hc : ∀ y, G.Adj v y → τ y = false
  · have hnb : ∀ w ∈ SCProb.occSet τ, ¬ G.Adj v w := fun w hw hadj => by
      have := hc w hadj
      simp [SCProb.occSet, this] at hw
    rw [if_pos hc]
    by_cases hI : IsIndep G (SCProb.occSet τ)
    · rw [if_pos (hiff.2 ⟨hI, hnb⟩), if_pos hI, prod_insert hvS]
    · rw [if_neg (fun h => hI (hiff.1 h).1), if_neg hI, mul_zero]
  · rw [if_neg hc, zero_mul]
    have hnI : ¬ IsIndep G (insert v (SCProb.occSet τ)) := by
      intro hI
      push Not at hc
      obtain ⟨y, hadj, hy⟩ := hc
      have hy' : τ y = true := by simpa using hy
      exact (hiff.1 hI).2 y (by simp [SCProb.occSet, hy']) hadj
    rw [if_neg hnI]

/-- On the fiber of `(T − v) ∖ N` (with `N ⊇` the neighbours of `v` in `T − v`), the neighbours of
`v` are all vacant iff `v` has no occupied neighbour off `J` in `σ`. -/
lemma nlstep_fiber_nbr {J T N : Finset V} {σ : V → Bool} {v : V} (hTJ : T ⊆ J)
    (hN : ∀ y ∈ T.erase v, G.Adj v y → y ∈ N) {τ : V → Bool}
    (hτ : τ ∈ fiberOff ((T.erase v) \ N) (zeroOut J σ)) :
    (∀ y, G.Adj v y → τ y = false) ↔ (∀ y, G.Adj v y → y ∉ J → σ y = false) := by
  simp only [fiberOff, mem_filter, mem_univ, true_and] at hτ
  constructor
  · intro h y hadj hyJ
    have hyD : y ∉ (T.erase v) \ N := fun hy => hyJ (hTJ (mem_erase.1 (mem_sdiff.1 hy).1).2)
    have e := hτ y hyD
    have e2 : zeroOut J σ y = σ y := by unfold zeroOut; simp [hyJ]
    rw [← e2, ← e]; exact h y hadj
  · intro h y hadj
    have hyD : y ∉ (T.erase v) \ N := by
      intro hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      exact hy2 (hN y hy1 hadj)
    rw [hτ y hyD]
    unfold zeroOut
    by_cases hyJ : y ∈ J
    · simp [hyJ]
    · simp [hyJ, h y hadj hyJ]

/-- **The hard-core parent factor**: `μ(τ'^{v←1}) = λ'_v μ(τ')` on the fiber. -/
lemma nlstep_hcMu_update (lam : V → ℝ) {J T N : Finset V} {σ : V → Bool} {v : V} (hTJ : T ⊆ J)
    (hvT : v ∈ T) (hN : ∀ y ∈ T.erase v, G.Adj v y → y ∈ N) {τ : V → Bool}
    (hτ : τ ∈ fiberOff ((T.erase v) \ N) (zeroOut J σ)) :
    SCProb.hcMu G lam (Function.update τ v true) =
      nlstepAct G lam J σ v * SCProb.hcMu G lam τ := by
  have hτv : τ v = false := by
    have h1 := hτ
    simp only [fiberOff, mem_filter, mem_univ, true_and] at h1
    rw [h1 v (by simp), nlstep_zeroOut_mem (hTJ hvT)]
  have heq := nlstep_fiber_nbr G hTJ hN hτ
  unfold SCProb.hcMu nlstepAct
  rw [nlstep_hcWeight_update G lam hτv]
  by_cases hc : ∀ y, G.Adj v y → y ∉ J → σ y = false
  · rw [if_pos (heq.2 hc), if_pos hc, mul_div_assoc]
  · rw [if_neg (fun h => hc (heq.1 h)), if_neg hc, zero_mul, zero_div, zero_mul]

/-- The `μ`-family identity `Z¹_μ(T, v) = λ'_v Z_μ((T − v) ∖ N)`. -/
lemma nlstep_mu_Z1 (lam : V → ℝ) {J T N : Finset V} {σ : V → Bool} {v : V} (hTJ : T ⊆ J)
    (hvT : v ∈ T) (hN1 : ∀ y ∈ N, G.Adj v y ∧ y ∈ J) (hN2 : ∀ y ∈ T.erase v, G.Adj v y → y ∈ N) :
    nlstepZ1 (SCProb.hcMu G lam) (zeroOut J σ) T v =
      nlstepAct G lam J σ v * nlstepZ (SCProb.hcMu G lam) (zeroOut J σ) ((T.erase v) \ N) := by
  rw [nlstep_Z1_eq_sum (G := G) (nlstep_hcMu_indep G) hvT (nlstep_zeroOut_mem (hTJ hvT))
    (fun y hy => ⟨(hN1 y hy).1, nlstep_zeroOut_mem (hN1 y hy).2⟩)]
  unfold nlstepZ
  rw [mul_sum]
  exact sum_congr rfl fun τ hτ => nlstep_hcMu_update G lam hTJ hvT hN2 hτ

/-- **The tilted parent factor**: `e^{−h_v} λ'_v Z_ν(D) ≤ Z¹_ν(T, v) ≤ e^{h_v} λ'_v Z_ν(D)`,
`D = (T − v) ∖ N`, by the flip bound on the feasible flips at `v`. -/
lemma nlstep_tilt_bounds {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {B : (V → Bool) → ℝ}
    {h : V → ℝ} (hB : IsFlipBound G lam B h) {J T N : Finset V} {σ : V → Bool} {v : V}
    (hTJ : T ⊆ J) (hvT : v ∈ T) (hN1 : ∀ y ∈ N, G.Adj v y ∧ y ∈ J)
    (hN2 : ∀ y ∈ T.erase v, G.Adj v y → y ∈ N) :
    Real.exp (-h v) * (nlstepAct G lam J σ v *
        nlstepZ (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) ((T.erase v) \ N)) ≤
      nlstepZ1 (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) T v ∧
    nlstepZ1 (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) T v ≤
      Real.exp (h v) * (nlstepAct G lam J σ v *
        nlstepZ (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) ((T.erase v) \ N)) := by
  have hμ0 : ∀ τ, 0 ≤ SCProb.hcMu G lam τ := hcMu_nonneg G hlam
  have hact0 : 0 ≤ nlstepAct G lam J σ v := by
    unfold nlstepAct; split_ifs
    · exact hlam v
    · exact le_rfl
  rw [nlstep_Z1_eq_sum (G := G) (fun τ hτ => nlstep_hcMu_indep G τ (nlstep_tilt_ne G B τ hτ))
    hvT (nlstep_zeroOut_mem (hTJ hvT))
    (fun y hy => ⟨(hN1 y hy).1, nlstep_zeroOut_mem (hN1 y hy).2⟩)]
  unfold nlstepZ
  simp only [mul_sum]
  -- termwise
  have key : ∀ τ ∈ fiberOff ((T.erase v) \ N) (zeroOut J σ),
      Real.exp (-h v) * (nlstepAct G lam J σ v * SCProb.tilt (SCProb.hcMu G lam) B τ) ≤
        SCProb.tilt (SCProb.hcMu G lam) B (Function.update τ v true) ∧
      SCProb.tilt (SCProb.hcMu G lam) B (Function.update τ v true) ≤
        Real.exp (h v) * (nlstepAct G lam J σ v * SCProb.tilt (SCProb.hcMu G lam) B τ) := by
    intro τ hτ
    have hτv : τ v = false := by
      have h1 := hτ
      simp only [fiberOff, mem_filter, mem_univ, true_and] at h1
      rw [h1 v (by simp), nlstep_zeroOut_mem (hTJ hvT)]
    have hup := nlstep_hcMu_update G lam hTJ hvT hN2 hτ
    have hm0 : 0 ≤ nlstepAct G lam J σ v * SCProb.hcMu G lam τ := mul_nonneg hact0 (hμ0 τ)
    have hZs0 : 0 ≤ ∑ ω, SCProb.hcMu G lam ω * Real.exp (B ω) :=
      sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (Real.exp_pos _).le
    unfold SCProb.tilt
    rw [hup]
    set Zs := ∑ ω, SCProb.hcMu G lam ω * Real.exp (B ω) with hZs
    set m := nlstepAct G lam J σ v * SCProb.hcMu G lam τ with hm
    have r1 : Real.exp (-h v) * (nlstepAct G lam J σ v * (SCProb.hcMu G lam τ * Real.exp (B τ) / Zs))
        = m * (Real.exp (-h v) * Real.exp (B τ)) / Zs := by rw [hm]; ring
    have r2 : Real.exp (h v) * (nlstepAct G lam J σ v * (SCProb.hcMu G lam τ * Real.exp (B τ) / Zs))
        = m * (Real.exp (h v) * Real.exp (B τ)) / Zs := by rw [hm]; ring
    rw [r1, r2]
    rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · -- a feasible flip at `v`
      have hμτ : 0 < SCProb.hcMu G lam τ := lt_of_le_of_ne (hμ0 τ) (fun h' => by
        rw [hm, ← h', mul_zero] at hpos; exact lt_irrefl 0 hpos)
      have hflip : SCProb.flipAt τ v = Function.update τ v true := by
        unfold SCProb.flipAt; rw [hτv]; rfl
      have hw1 : 0 < SCProb.hcWeight G lam τ := nlstep_hcWeight_pos G hlam hμτ
      have hw2 : 0 < SCProb.hcWeight G lam (SCProb.flipAt τ v) := by
        rw [hflip]
        refine nlstep_hcWeight_pos G hlam ?_
        rw [hup]; exact hpos
      have hfl := hB τ v hw1 hw2
      rw [hflip] at hfl
      obtain ⟨hl, hr⟩ := abs_le.1 hfl
      have hlo : Real.exp (-h v) * Real.exp (B τ) ≤ Real.exp (B (Function.update τ v true)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have hhi : Real.exp (B (Function.update τ v true)) ≤ Real.exp (h v) * Real.exp (B τ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hm0) hZs0,
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hm0) hZs0⟩
  exact ⟨sum_le_sum fun τ hτ => (key τ hτ).1, sum_le_sum fun τ hτ => (key τ hτ).2⟩

lemma nlstep_tilt_nonneg {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (B : (V → Bool) → ℝ)
    (τ : V → Bool) : 0 ≤ SCProb.tilt (SCProb.hcMu G lam) B τ := by
  unfold SCProb.tilt
  exact div_nonneg (mul_nonneg (hcMu_nonneg G hlam τ) (Real.exp_pos _).le)
    (sum_nonneg fun ω _ => mul_nonneg (hcMu_nonneg G hlam ω) (Real.exp_pos _).le)

lemma nlstep_tilt_pos {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (B : (V → Bool) → ℝ)
    {τ : V → Bool} (h : 0 < SCProb.hcMu G lam τ) : 0 < SCProb.tilt (SCProb.hcMu G lam) B τ := by
  unfold SCProb.tilt
  have h1 : 0 < SCProb.hcMu G lam τ * Real.exp (B τ) := mul_pos h (Real.exp_pos _)
  exact div_pos h1 (lt_of_lt_of_le h1 (single_le_sum
    (fun ω _ => mul_nonneg (hcMu_nonneg G hlam ω) (Real.exp_pos _).le) (mem_univ τ)))

lemma nlstep_act_nonneg {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (J : Finset V) (σ : V → Bool)
    (v : V) : 0 ≤ nlstepAct G lam J σ v := by
  unfold nlstepAct; split_ifs
  · exact hlam v
  · exact le_rfl

/-- The conditioned activities stay in `[0, λ_c]`. -/
lemma nlstep_act_subcrit {d : ℕ} {lam : V → ℝ} (hlam : IsSubcrit d lam) (J : Finset V)
    (σ : V → Bool) : IsSubcrit d (nlstepAct G lam J σ) := by
  intro v
  unfold nlstepAct; split_ifs
  · exact hlam v
  · exact ⟨le_rfl, le_trans (hlam v).1 (hlam v).2⟩

lemma nlstep_subG_adj {J : Finset V} {x y : V} :
    (subG G J).Adj x y ↔ G.Adj x y ∧ x ∈ J ∧ y ∈ J := Iff.rfl

/-- The canonical slot order of `G' = subG G J`. -/
def nlstepOrd (J : Finset V) : Finset V → V → List V :=
  fun T v => ((T.erase v).filter ((subG G J).Adj v)).toList

lemma nlstep_isSlotOrder (J : Finset V) : SCGen.IsSlotOrder (subG G J) (nlstepOrd G J) :=
  SCGen.isSlotOrder_canon (G := subG G J)

/-- The slot list of `(T, v)`, `T ⊆ J`: neighbours of `v` in `J`, and every neighbour of `v` in
`T − v` is listed. -/
lemma nlstep_slot {J T : Finset V} (hTJ : T ⊆ J) {v : V} (hvT : v ∈ T) :
    (∀ y ∈ (nlstepOrd G J T v).toFinset, G.Adj v y ∧ y ∈ J) ∧
      (∀ y ∈ T.erase v, G.Adj v y → y ∈ (nlstepOrd G J T v).toFinset) := by
  constructor
  · intro y hy
    simp only [nlstepOrd, List.mem_toFinset, mem_toList, mem_filter, nlstep_subG_adj] at hy
    exact ⟨hy.2.1, hy.2.2.2⟩
  · intro y hy hadj
    simp only [nlstepOrd, List.mem_toFinset, mem_toList, mem_filter, nlstep_subG_adj]
    exact ⟨hy, hadj, hTJ hvT, hTJ (mem_erase.1 hy).2⟩

lemma nlstep_ord_length {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (J T : Finset V) (v : V) :
    (nlstepOrd G J T v).length ≤ d + 1 := by
  unfold nlstepOrd
  rw [length_toList]
  have hsub : (T.erase v).filter ((subG G J).Adj v) ⊆ G.neighborFinset v := by
    intro y hy
    rw [mem_filter, nlstep_subG_adj] at hy
    exact (G.mem_neighborFinset v y).2 hy.2.1
  calc ((T.erase v).filter ((subG G J).Adj v)).card ≤ (G.neighborFinset v).card := card_le_card hsub
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ d + 1 := hdeg v

lemma nlstep_subG_degree {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (J : Finset V) :
    ∀ v, (subG G J).degree v ≤ d + 1 := by
  intro v
  have hsub : (subG G J).neighborFinset v ⊆ G.neighborFinset v := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, nlstep_subG_adj] at hy
    exact (G.mem_neighborFinset v y).2 hy.1
  calc (subG G J).degree v = ((subG G J).neighborFinset v).card :=
        ((subG G J).card_neighborFinset_eq_degree v).symm
    _ ≤ (G.neighborFinset v).card := card_le_card hsub
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ d + 1 := hdeg v

lemma nlstep_subG_nbr {J : Finset V} {x : V} (hx : x ∈ J) :
    (subG G J).neighborFinset x = (G.neighborFinset x).filter (fun y => y ∈ J) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, nlstep_subG_adj, mem_filter, SimpleGraph.mem_neighborFinset]
  tauto

/-- `condOcc` given the spins off `J` only sees `σ` off `J`. -/
lemma nlstep_condOcc_zeroOut (w : (V → Bool) → ℝ) (J : Finset V) (x : V) (σ : V → Bool) :
    condOcc w J x σ = condOcc w J x (zeroOut J σ) := by
  have hz : ∀ τ : V → Bool, (∀ y, y ∉ J → τ y = σ y) ↔ (∀ y, y ∉ J → τ y = zeroOut J σ y) := by
    intro τ
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have : zeroOut J σ y = σ y := by unfold zeroOut; simp [hy]
    rw [this]
  unfold condOcc
  congr 1
  · exact sum_congr (filter_congr fun τ _ => by rw [hz τ]) fun _ _ => rfl
  · exact sum_congr (filter_congr fun τ _ => hz τ) fun _ _ => rfl

/-- The parent log-factor of the tilted family: `θ_T(v) = log(Z¹_ν(T,v)/(λ'_v Z_ν((T−v)∖N(v))))`,
i.e. `log E[e^{B(σ^{v←1})−B(σ)}]` under `ν` conditioned on `v` and its neighbours in `T` vacant,
`J ∖ T` vacant and `σ` off `J` (`0` when `λ'_v = 0`). -/
def nlstepTheta (lam : V → ℝ) (B : (V → Bool) → ℝ) (J : Finset V) (σ : V → Bool)
    (T : Finset V) (v : V) : ℝ :=
  Real.log (nlstepZ1 (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) T v /
    (nlstepAct G lam J σ v * nlstepZ (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ)
      ((T.erase v) \ (nlstepOrd G J T v).toFinset)))

/-- **The `μ`-conditional occupancies form a recursion family** (activities `λ'`, `θ = 0`). -/
lemma nlstep_famP {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {J : Finset V} {σ : V → Bool}
    (h0 : 0 < SCProb.hcMu G lam (zeroOut J σ)) :
    IsRecFam (nlstepOrd G J) J (nlstepAct G lam J σ) (fun _ _ => 0)
      (fun T v => condOcc (SCProb.hcMu G lam) T v (zeroOut J σ)) := by
  intro T hT v hv
  obtain ⟨hs1, hs2⟩ := nlstep_slot G hT hv
  refine nlstep_rec (hcMu_nonneg G hlam) h0 (nlstep_zeroOut_mem (hT hv))
    (fun u hu => nlstep_zeroOut_mem (hs1 u (List.mem_toFinset.2 hu)).2)
    (a := nlstepAct G lam J σ v * Real.exp 0)
    (mul_nonneg (nlstep_act_nonneg G hlam J σ v) (Real.exp_pos _).le) ?_
  rw [Real.exp_zero, mul_one]
  exact nlstep_mu_Z1 G lam hT hv hs1 hs2

/-- **The `ν`-conditional occupancies form a recursion family** (activities `λ'`, parent
log-factors `θ = nlstepTheta`): "first factor the probability of all neighbors vacant in the tilted
law by the ordered rule. On that restricted law one must additionally multiply by the expectation of
`exp(B(x=1)−B(x=0))`". -/
lemma nlstep_famP' {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {B : (V → Bool) → ℝ} {h : V → ℝ}
    (hB : IsFlipBound G lam B h) {J : Finset V} {σ : V → Bool}
    (h0 : 0 < SCProb.tilt (SCProb.hcMu G lam) B (zeroOut J σ)) :
    IsRecFam (nlstepOrd G J) J (nlstepAct G lam J σ) (nlstepTheta G lam B J σ)
      (fun T v => condOcc (SCProb.tilt (SCProb.hcMu G lam) B) T v (zeroOut J σ)) := by
  intro T hT v hv
  obtain ⟨hs1, hs2⟩ := nlstep_slot G hT hv
  have hν0 := nlstep_tilt_nonneg G hlam B
  refine nlstep_rec hν0 h0 (nlstep_zeroOut_mem (hT hv))
    (fun u hu => nlstep_zeroOut_mem (hs1 u (List.mem_toFinset.2 hu)).2)
    (a := nlstepAct G lam J σ v * Real.exp (nlstepTheta G lam B J σ T v))
    (mul_nonneg (nlstep_act_nonneg G hlam J σ v) (Real.exp_pos _).le) ?_
  obtain ⟨hlo, hhi⟩ := nlstep_tilt_bounds G hlam hB hT hv hs1 hs2 (σ := σ)
  have hZ1nn := nlstep_Z1_nonneg hν0 (zeroOut J σ) T v
  rcases (nlstep_act_nonneg G hlam J σ v).eq_or_lt with ha0 | hpos
  · rw [← ha0] at hhi ⊢
    rw [zero_mul, mul_zero] at hhi
    rw [zero_mul, zero_mul]
    linarith
  · have hD := nlstep_Z_pos hν0 h0 ((T.erase v) \ (nlstepOrd G J T v).toFinset)
    have hden := mul_pos hpos hD
    have hr : 0 < nlstepZ1 (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) T v /
        (nlstepAct G lam J σ v * nlstepZ (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ)
          ((T.erase v) \ (nlstepOrd G J T v).toFinset)) :=
      div_pos (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hden) hlo) hden
    unfold nlstepTheta
    rw [Real.exp_log hr]
    field_simp

/-- **The parent factor lies between `e^{−h_v}` and `e^{h_v}`**: `|θ_T(v)| ≤ h_v`. -/
lemma nlstep_theta_bound {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {B : (V → Bool) → ℝ}
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hB : IsFlipBound G lam B h) {J : Finset V}
    {σ : V → Bool} (h0 : 0 < SCProb.tilt (SCProb.hcMu G lam) B (zeroOut J σ)) :
    ∀ T ⊆ J, ∀ v ∈ T, |nlstepTheta G lam B J σ T v| ≤ h v := by
  intro T hT v hv
  obtain ⟨hs1, hs2⟩ := nlstep_slot G hT hv
  have hν0 := nlstep_tilt_nonneg G hlam B
  obtain ⟨hlo, hhi⟩ := nlstep_tilt_bounds G hlam hB hT hv hs1 hs2 (σ := σ)
  unfold nlstepTheta
  rcases (nlstep_act_nonneg G hlam J σ v).eq_or_lt with ha0 | hpos
  · rw [← ha0, zero_mul, div_zero, Real.log_zero, abs_zero]; exact hh v
  · have hD := nlstep_Z_pos hν0 h0 ((T.erase v) \ (nlstepOrd G J T v).toFinset)
    have hden := mul_pos hpos hD
    have hr : 0 < nlstepZ1 (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ) T v /
        (nlstepAct G lam J σ v * nlstepZ (SCProb.tilt (SCProb.hcMu G lam) B) (zeroOut J σ)
          ((T.erase v) \ (nlstepOrd G J T v).toFinset)) :=
      div_pos (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hden) hlo) hden
    rw [abs_le]
    constructor
    · rw [Real.le_log_iff_exp_le hr, le_div_iff₀ hden]; exact hlo
    · rw [Real.log_le_iff_le_exp hr, div_le_iff₀ hden]; exact hhi

end nlstep_hc

/-! ## 3. Recursion families: children, range, upper bound, vacancy product -/

section nlstep_recfam

variable {V : Type*} [DecidableEq V]

/-- The children of `(T, v)` under a slot order (prefixed copy of `rg_child`). -/
lemma nlstep_child {G : SimpleGraph V} [DecidableRel G.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {v : V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids (T.erase v) (ord T v)) :
    p.1 ⊆ T.erase v ∧ p.2 ∈ p.1 ∧ p.2 ≠ v ∧ G.Adj v p.2 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have hsl : ∀ x ∈ ord T v, x ∈ T.erase v := fun x hx => by
    obtain ⟨hxT, hxv, -⟩ := ((hord T v).2 x).1 hx
    exact mem_erase.2 ⟨hxv, hxT⟩
  have hroot := SCGen.kids_root_mem hsl (hord T v).1 hp
  obtain ⟨-, hne, hadj⟩ := ((hord T v).2 p.2).1 h2
  exact ⟨h1, hroot, hne, hadj⟩

/-- Values of a recursion family with nonnegative activities lie in `[0, 1)` (prefixed copy of
`rg_recFam_range`). -/
lemma nlstep_recFam_range {G : SimpleGraph V} [DecidableRel G.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {S : Finset V} {lam : V → ℝ} (hl : ∀ x, 0 ≤ lam x)
    {θ P : Finset V → V → ℝ} (hP : IsRecFam ord S lam θ P) :
    ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ P T v ∧ P T v < 1 := by
  suffices H : ∀ n : ℕ, ∀ T ⊆ S, T.card ≤ n → ∀ v ∈ T, 0 ≤ P T v ∧ P T v < 1 from
    fun T hT v hv => H _ T hT le_rfl v hv
  intro n
  induction n with
  | zero =>
    intro T _ hc v hv
    have := card_pos.2 ⟨v, hv⟩
    omega
  | succ n ih =>
    intro T hTS hc v hv
    have hR : 0 < recProd ord P T v := by
      unfold recProd
      apply List.prod_pos
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h1, hroot, -, -⟩ := nlstep_child hord hp
      have hcard : p.1.card ≤ n := by
        have h3 := card_le_card h1
        rw [card_erase_of_mem hv] at h3
        omega
      have := ih p.1 (h1.trans ((erase_subset v T).trans hTS)) hcard p.2 hroot
      linarith [this.2]
    rw [hP T hTS v hv]
    have hx : 0 ≤ lam v * Real.exp (θ T v) * recProd ord P T v :=
      mul_nonneg (mul_nonneg (hl v) (Real.exp_pos _).le) hR.le
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]
      linarith

/-- A list of reals in `[m, 1]`, `m ≥ 0`, has product in `[m^length, 1]`. -/
lemma nlstep_list_prod_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∀ l : List ℝ, (∀ x ∈ l, m ≤ x ∧ x ≤ 1) → m ^ l.length ≤ l.prod ∧ l.prod ≤ 1
  | [], _ => by simp
  | x :: l, hl => by
    have ih := nlstep_list_prod_bounds hm l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x (by simp)
    have hp0 : 0 ≤ l.prod := le_trans (pow_nonneg hm _) ih.1
    simp only [List.length_cons, List.prod_cons, pow_succ]
    constructor
    · rw [mul_comm (m ^ l.length) m]
      exact mul_le_mul hx.1 ih.1 (pow_nonneg hm _) (le_trans hm hx.1)
    · calc x * l.prod ≤ 1 * 1 := mul_le_mul hx.2 ih.2 hp0 zero_le_one
        _ = 1 := one_mul 1

/-- The vacancy product of a recursion family whose values are `≤ 1 − m` lies in
`[m^{|ord T v|}, 1]`. -/
lemma nlstep_recProd_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {S : Finset V} {lam : V → ℝ}
    (hl : ∀ x, 0 ≤ lam x) {θ P : Finset V → V → ℝ} (hP : IsRecFam ord S lam θ P) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ T ⊆ S, ∀ v ∈ T, P T v ≤ 1 - m) {T : Finset V} (hT : T ⊆ S) {v : V}
    (hv : v ∈ T) :
    m ^ (ord T v).length ≤ recProd ord P T v ∧ recProd ord P T v ≤ 1 := by
  have hr := nlstep_recFam_range hord hl hP
  have H := nlstep_list_prod_bounds hm0
    ((SCGen.kids (T.erase v) (ord T v)).map (fun p => 1 - P p.1 p.2)) (by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h1, hroot, -, -⟩ := nlstep_child hord hp
      have hsub : p.1 ⊆ S := h1.trans ((erase_subset v T).trans hT)
      have := hr p.1 hsub p.2 hroot
      have := hm p.1 hsub p.2 hroot
      constructor <;> linarith)
  rw [List.length_map, SCGen.length_kids] at H
  exact H

/-- Values of a recursion family with activities in `[0, λ_c]` and parent log-factors `θ ≤ 1` are
at most `pbarPos d = eλ_c/(1+eλ_c)`. -/
lemma nlstep_recFam_le_pbar [Fintype V] {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {S : Finset V}
    {lam : V → ℝ} (hl : IsSubcrit d lam) {θ P : Finset V → V → ℝ}
    (hθ : ∀ T ⊆ S, ∀ v ∈ T, θ T v ≤ 1) (hP : IsRecFam ord S lam θ P) :
    ∀ T ⊆ S, ∀ v ∈ T, P T v ≤ pbarPos d := by
  intro T hT v hv
  have hl0 : ∀ x, 0 ≤ lam x := fun x => (hl x).1
  obtain ⟨-, hR1⟩ := nlstep_recProd_bounds hord hl0 hP le_rfl
    (fun T' hT' v' hv' => by
      have := (nlstep_recFam_range hord hl0 hP T' hT' v' hv').2; linarith) hT hv
  rw [hP T hT v hv]
  have hRnn : 0 ≤ recProd ord P T v := by
    have := (nlstep_recFam_range hord hl0 hP)
    unfold recProd
    apply List.prod_nonneg
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, hroot, -, -⟩ := nlstep_child hord hp
    have := this p.1 (h1.trans ((erase_subset v T).trans hT)) p.2 hroot
    linarith [this.2]
  set X := lam v * Real.exp (θ T v) * recProd ord P T v with hX
  set Y := Real.exp 1 * lamc d with hY
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (hl0 v) (Real.exp_pos _).le) hRnn
  have hXY : X ≤ Y := by
    have h1 : lam v * Real.exp (θ T v) ≤ lamc d * Real.exp 1 :=
      mul_le_mul (hl v).2 (Real.exp_le_exp.2 (hθ T hT v hv)) (Real.exp_pos _).le
        (le_trans (hl v).1 (hl v).2)
    calc X ≤ lam v * Real.exp (θ T v) * 1 :=
          mul_le_mul_of_nonneg_left hR1 (mul_nonneg (hl0 v) (Real.exp_pos _).le)
      _ ≤ lamc d * Real.exp 1 := by rw [mul_one]; exact h1
      _ = Y := by rw [hY, mul_comm]
  unfold pbarPos
  rw [← hY, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end nlstep_recfam

/-! ## 4. The Bernoulli relative entropy -/

/-- `bernKL p p' ≤ (p − p')²/(p'(1 − p'))` (the χ² bound, `log z ≤ z − 1`). -/
lemma nlstep_bernKL_le {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 < p') (hq1 : p' < 1) :
    bernKL p p' ≤ (p - p') ^ 2 / (p' * (1 - p')) := by
  have h1 : p * Real.log (p / p') ≤ p * (p / p' - 1) := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hq0)) hp0
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - p')) ≤ (1 - p) * ((1 - p) / (1 - p') - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))) (by linarith)
  have hq1' : (1 - p') ≠ 0 := by linarith
  have e : p * (p / p' - 1) + (1 - p) * ((1 - p) / (1 - p') - 1) =
      (p - p') ^ 2 / (p' * (1 - p')) := by
    field_simp
    ring
  unfold bernKL
  linarith

/-- `(p − p')² ≤ 2(p + p')(angY p' − angY p)²` on `[0, 1)`: `p = tanh²(angY p)` and `tanh` is
`1`-Lipschitz. -/
lemma nlstep_sq_le {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ p') (hq1 : p' < 1) :
    (p - p') ^ 2 ≤ 2 * (p + p') * (angY p' - angY p) ^ 2 := by
  have e : p = Real.tanh (angY p) ^ 2 := by
    have := cs_v_eq (v := 1 - p) (by linarith) (by linarith)
    unfold angY
    linarith
  have e' : p' = Real.tanh (angY p') ^ 2 := by
    have := cs_v_eq (v := 1 - p') (by linarith) (by linarith)
    unfold angY
    linarith
  have hlip : (Real.tanh (angY p) - Real.tanh (angY p')) ^ 2 ≤ (angY p' - angY p) ^ 2 := by
    have := am_tanh_lip (angY p) (angY p')
    rw [← sq_abs (Real.tanh (angY p) - Real.tanh (angY p')),
      show (angY p' - angY p) ^ 2 = |angY p - angY p'| ^ 2 by rw [sq_abs]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : (Real.tanh (angY p) + Real.tanh (angY p')) ^ 2 ≤ 2 * (p + p') := by
    have := sq_nonneg (Real.tanh (angY p) - Real.tanh (angY p'))
    have hpp : 2 * (p + p') = 2 * (Real.tanh (angY p) ^ 2 + Real.tanh (angY p') ^ 2) := by
      rw [← e, ← e']
    rw [hpp]
    nlinarith
  calc (p - p') ^ 2 = (Real.tanh (angY p) ^ 2 - Real.tanh (angY p') ^ 2) ^ 2 := by rw [← e, ← e']
    _ = (Real.tanh (angY p) - Real.tanh (angY p')) ^ 2 *
          (Real.tanh (angY p) + Real.tanh (angY p')) ^ 2 := by ring
    _ ≤ (angY p' - angY p) ^ 2 * (2 * (p + p')) :=
        mul_le_mul hlip h2 (sq_nonneg _) (sq_nonneg _)
    _ = 2 * (p + p') * (angY p' - angY p) ^ 2 := by ring

/-- The final real-number estimate: from the two recursion forms at the root (`p = aR/(1+aR)`,
`p' = ae^θR'/(1+ae^θR')`, `R ≤ 1`, `R' ≥ (1−p̄)^{d+1}`, `θ ≥ −1`, `p' ≤ p̄`) and the angle bound
`|angY p' − angY p| ≤ C_A`: `bernKL p p' ≤ 2(K+1)/(1−p̄) · C_A²`, `K = e/(1−p̄)^{d+2}`. -/
lemma nlstep_kl_final {d : ℕ} {pb a R R' θ p p' CA : ℝ} (hpb1 : pb < 1) (ha : 0 ≤ a)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hR' : (1 - pb) ^ (d + 1) ≤ R') (hθ : -1 ≤ θ)
    (hp : p = a * R / (1 + a * R)) (hp' : p' = a * Real.exp θ * R' / (1 + a * Real.exp θ * R'))
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ p') (hq1 : p' ≤ pb)
    (hD : |angY p' - angY p| ≤ CA) :
    bernKL p p' ≤ 2 * (Real.exp 1 / (1 - pb) ^ (d + 2) + 1) / (1 - pb) * CA ^ 2 := by
  have hm : 0 < 1 - pb := by linarith
  set K := Real.exp 1 / (1 - pb) ^ (d + 2) with hK
  have hK0 : 0 ≤ K := div_nonneg (Real.exp_pos _).le (pow_nonneg hm.le _)
  rcases ha.eq_or_lt with ha0 | hapos
  · have e1 : p = 0 := by rw [hp, ← ha0]; simp
    have e2 : p' = 0 := by rw [hp', ← ha0]; simp
    rw [e1, e2]
    have : bernKL 0 0 = 0 := by simp [bernKL]
    rw [this]
    exact mul_nonneg (div_nonneg (by positivity) hm.le) (sq_nonneg _)
  · have hR'0 : 0 ≤ R' := le_trans (pow_nonneg hm.le _) hR'
    set X := a * Real.exp θ * R' with hX
    have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) hR'0
    have hXlo : a * Real.exp (-1) * (1 - pb) ^ (d + 1) ≤ X :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hθ) ha) hR'
        (pow_nonneg hm.le _) (mul_nonneg ha (Real.exp_pos _).le)
    have h1X : 0 < 1 + X := by linarith
    have hpX : X * (1 - pb) ≤ p' := by
      rw [hp'] at hq1 ⊢
      rw [le_div_iff₀ h1X]
      rw [div_le_iff₀ h1X] at hq1
      nlinarith [mul_le_mul_of_nonneg_left hq1 hX0]
    have hq0' : a * Real.exp (-1) * (1 - pb) ^ (d + 2) ≤ p' := by
      calc a * Real.exp (-1) * (1 - pb) ^ (d + 2)
          = a * Real.exp (-1) * (1 - pb) ^ (d + 1) * (1 - pb) := by ring
        _ ≤ X * (1 - pb) := mul_le_mul_of_nonneg_right hXlo hm.le
        _ ≤ p' := hpX
    have hqpos : 0 < p' := lt_of_lt_of_le (by positivity) hq0'
    have hpa : p ≤ a := by
      have haR0 : 0 ≤ a * R := mul_nonneg ha hR0
      rw [hp]
      calc a * R / (1 + a * R) ≤ a * R := div_le_self haR0 (by linarith)
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left hR1 ha
        _ = a := mul_one a
    have hpK : p ≤ K * p' := by
      have e : a = K * (a * Real.exp (-1) * (1 - pb) ^ (d + 2)) := by
        have hpow : (1 - pb) ^ (d + 2) ≠ 0 := pow_ne_zero _ hm.ne'
        have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        rw [hK, div_mul_eq_mul_div, eq_div_iff hpow]
        linear_combination (-(a * (1 - pb) ^ (d + 2))) * this
      calc p ≤ a := hpa
        _ = K * (a * Real.exp (-1) * (1 - pb) ^ (d + 2)) := e
        _ ≤ K * p' := mul_le_mul_of_nonneg_left hq0' hK0
    have hq1' : p' < 1 := lt_of_le_of_lt hq1 hpb1
    have hKL := nlstep_bernKL_le hp0 hp1 hqpos hq1'
    have hsq := nlstep_sq_le hp0 hp1 hq0 hq1'
    have hD2 : (angY p' - angY p) ^ 2 ≤ CA ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have hden : 0 < p' * (1 - p') := mul_pos hqpos (by linarith)
    calc bernKL p p' ≤ (p - p') ^ 2 / (p' * (1 - p')) := hKL
      _ ≤ 2 * (K + 1) * p' * CA ^ 2 / (p' * (1 - p')) := by
          apply div_le_div_of_nonneg_right _ hden.le
          calc (p - p') ^ 2 ≤ 2 * (p + p') * (angY p' - angY p) ^ 2 := hsq
            _ ≤ 2 * ((K + 1) * p') * CA ^ 2 :=
                mul_le_mul (by linarith) hD2 (sq_nonneg _) (by positivity)
            _ = 2 * (K + 1) * p' * CA ^ 2 := by ring
      _ = 2 * (K + 1) * CA ^ 2 / (1 - p') := by
          have : (1 - p') ≠ 0 := by linarith
          field_simp
      _ ≤ 2 * (K + 1) * CA ^ 2 / (1 - pb) :=
          div_le_div_of_nonneg_left (by positivity) hm (by linarith)
      _ = 2 * (K + 1) / (1 - pb) * CA ^ 2 := by ring

/-! ## 5. The theorem -/

/-- **[NL-STEP] from [ROOT-GEN]** (`PosNLStepStmt`, `SCPositiveStmts.lean:429`; hypothesis
`PosRootGenStmt`, `SCPositiveSplit.lean:151`). positive.md §5: "Under any further feasible
conditioning on fixed spins, compare the available-site probabilities in these two laws. Each
directed update under `ν` has the usual child factors, with the parent activity multiplied by a
factor between `e^{−h_x}` and `e^{h_x}`. … Thus (F4) applies throughout. … the conditional
Bernoulli relative entropy in either direction is at most `C` times the squared angle change … For a
remaining vertex `x` the angle change is bounded by `a_t(x)=C(h_x+Σ_{y∼x, y∈J_t}u^{J_t}_{x→y})`."
Constant `C = 2(K+1)C_R²/(1−p̄)`, `K = e/(1−p̄)^{d+2}`, `p̄ = pbarPos d`, `C_R` from [ROOT-GEN]. -/
theorem nl_step_proof {d : ℕ} (hd : 2 ≤ d) (h_root_gen : PosRootGenStmt d) : PosNLStepStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄ hF4
  obtain ⟨CR, hCR0, hCR⟩ := h_root_gen q c C₄ hq1 hq2 hc hC₄ hF4
  have hpb0 : 0 ≤ pbarPos d := pbarPos_nonneg hd
  have hpb1 : pbarPos d < 1 := pbarPos_lt_one hd
  have hm : 0 < 1 - pbarPos d := by linarith
  refine ⟨2 * (Real.exp 1 / (1 - pbarPos d) ^ (d + 2) + 1) * CR ^ 2 / (1 - pbarPos d),
    div_nonneg (by positivity) hm.le, ?_⟩
  intro V _ _ G _ hdeg lam hlam B h hh hB J x σ hxJ hσ
  have hlam0 : ∀ y, 0 ≤ lam y := fun y => (hlam y).1
  have hh0 : ∀ y, 0 ≤ h y := fun y => (hh y).1
  -- the base configuration `σ₀ = zeroOut J σ` (σ off `J`, vacant on `J`) is feasible
  have hσw : 0 < SCProb.hcWeight G lam σ := nlstep_hcWeight_pos G hlam0 hσ
  have hμσ₀ : 0 < SCProb.hcMu G lam (zeroOut J σ) :=
    nlstep_hcMu_pos G hlam0 (hcWeight_pos_of_le G hlam0 hσw (zeroOut_le J σ))
  have hνσ₀ : 0 < SCProb.tilt (SCProb.hcMu G lam) B (zeroOut J σ) :=
    nlstep_tilt_pos G hlam0 B hμσ₀
  -- the two recursion families on `G' = subG G J`, `S = J`
  have hP := nlstep_famP G hlam0 hμσ₀
  have hP' := nlstep_famP' G hlam0 hB hνσ₀
  have hθ := nlstep_theta_bound G hlam0 hh0 hB hνσ₀
  have hlam' := nlstep_act_subcrit G hlam J σ
  have hlam'0 : ∀ y, 0 ≤ nlstepAct G lam J σ y := fun y => (hlam' y).1
  have hord := nlstep_isSlotOrder G J
  -- [ROOT-GEN] at the root `x`
  have hR := hCR V (subG G J) (nlstep_subG_degree G hdeg J) (nlstepAct G lam J σ) hlam' h hh
    (nlstepOrd G J) hord J (nlstepTheta G lam B J σ) _ _ hθ hP hP' x hxJ
  rw [nlstep_subG_nbr G hxJ] at hR
  have hA : |angY (condOcc (SCProb.tilt (SCProb.hcMu G lam) B) J x (zeroOut J σ)) -
      angY (condOcc (SCProb.hcMu G lam) J x (zeroOut J σ))| ≤
        CR * aBound G d q c C₄ h J x := hR
  -- the root recursions
  have hpe : condOcc (SCProb.hcMu G lam) J x (zeroOut J σ) =
      nlstepAct G lam J σ x * recProd (nlstepOrd G J)
          (fun T v => condOcc (SCProb.hcMu G lam) T v (zeroOut J σ)) J x /
        (1 + nlstepAct G lam J σ x * recProd (nlstepOrd G J)
          (fun T v => condOcc (SCProb.hcMu G lam) T v (zeroOut J σ)) J x) := by
    have := hP J subset_rfl x hxJ
    simp only [Real.exp_zero, mul_one] at this
    exact this
  have hpe' := hP' J subset_rfl x hxJ
  -- ranges and the vacancy products
  have hr := nlstep_recFam_range hord hlam'0 hP J subset_rfl x hxJ
  have hr' := nlstep_recFam_range hord hlam'0 hP' J subset_rfl x hxJ
  have hθ1 : ∀ T ⊆ J, ∀ v ∈ T, nlstepTheta G lam B J σ T v ≤ 1 := fun T hT v hv =>
    le_trans (le_abs_self _) (le_trans (hθ T hT v hv) (hh v).2)
  have hle := nlstep_recFam_le_pbar hord hlam' hθ1 hP'
  obtain ⟨hR0, hR1⟩ := nlstep_recProd_bounds hord hlam'0 hP le_rfl
    (fun T hT v hv => by
      have := (nlstep_recFam_range hord hlam'0 hP T hT v hv).2; linarith) subset_rfl hxJ
  obtain ⟨hR'0, -⟩ := nlstep_recProd_bounds hord hlam'0 hP' hm.le
    (fun T hT v hv => by have := hle T hT v hv; linarith) subset_rfl hxJ
  have hR'd : (1 - pbarPos d) ^ (d + 1) ≤ recProd (nlstepOrd G J)
      (fun T v => condOcc (SCProb.tilt (SCProb.hcMu G lam) B) T v (zeroOut J σ)) J x :=
    le_trans (pow_le_pow_of_le_one hm.le (by linarith) (nlstep_ord_length G hdeg J J x)) hR'0
  have hθx : -1 ≤ nlstepTheta G lam B J σ J x := by
    have := neg_abs_le (nlstepTheta G lam B J σ J x)
    have := hθ J subset_rfl x hxJ
    linarith [(hh x).2]
  -- conclude
  rw [nlstep_condOcc_zeroOut (SCProb.hcMu G lam) J x σ,
    nlstep_condOcc_zeroOut (SCProb.tilt (SCProb.hcMu G lam) B) J x σ]
  have key := nlstep_kl_final (d := d) hpb1 (hlam'0 x) (le_trans (pow_nonneg le_rfl _) hR0) hR1
    hR'd hθx hpe hpe' hr.1 hr.2 hr'.1 (hle J subset_rfl x hxJ) hA
  calc _ ≤ _ := key
    _ = 2 * (Real.exp 1 / (1 - pbarPos d) ^ (d + 2) + 1) * CR ^ 2 / (1 - pbarPos d) *
          aBound G d q c C₄ h J x ^ 2 := by ring

end CritFPTAS.SCPositive
