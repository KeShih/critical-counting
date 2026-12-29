import CritFPTAS.ahm2bDefs

/-!
# ahm2b node `rd8_S` (RD8): the bare `p₀`-moment of `S`

Frozen statement: `AHRDNodes.lean:207` (`CritFPTAS.AH.rd8_S`, v1); design report
`formalization/reports/AHM2-design.md` §6 (RD8 hint), §11.3–§11.4 (parallel proving plan), prover log
§11.8.  Source: `proof/readout.md:41–68`; binding change (b) of the simplification round (RD8
conditional on the bare **slot** path with the raw orders averaged, P1).

`may_assume` (taken verbatim as explicit hypotheses of `N.rd8_S` / `N.rd8_S_proof`):
* `H_r20_sum` — the frozen statement of (R20) `r20_sum` (`AHRDNodes.lean:134`);
* `H_expect_prod_blocks` — the frozen statement of BLOCKS `expect_prod_blocks` (`AHRDNodes.lean:93`)
  at `Type` (universes `0, 0, 0`).
No other hypothesis: everything else is derived from the fields of `RDHyps` (used: `names`,
`xsplit`, `r18`, `r18hom`, `length`, `fore`, `envBd`, `locl` clauses 1, 2, 4, `pcent`, `r19`,
`rd4` (`Wp_nonneg`, `Wp_sum`, `m_ge`), `oth`) and `RDConst.Ok`.

## Proof (sections of this file)

1. **Slots.** `bareRun`, hence `pivAt` and `maskBare`, depend only on the slot path
   (`bareRun_slots`, by induction, adapting `ScaleLocal.bareRun_slot`).
2. **SLOTLAW (P1).** Given the slot path `σ`, the (letter, priority) pair at word index `j` has law
   `piS σ j = d · genLaw` on the letters of slot `σ j` (`piS_sum`: `genLaw_eq_post`, `sum_genLaw`,
   `card_slot`); the slot fibre of `mass · postW` is `d^{-t} ∏_j piS` (`fib_sum`).  The hit law
   `revHitLaw` is a probability law with `revHitLaw τ b ≤ q_b` (`revHitLaw_sum`, `revHitLaw_nonneg`
   from the (R17) mass condition `sum_qRev_le_one`); the readout hidden law `hLaw` is a probability
   law (`hLaw_sum`, from `rd4`, `oth`, `drawLaw_sum_eq_one`).
3. **Conditioning.** `bareE` decomposes over slot paths with the indicator `indS σ ≥ 0`
   (`bareE_fiber`), so a fibrewise inequality gives `bareE G ≤ bareE G'` (`bareE_le_of_fiber`).
4. **BLOCKS on two families** (`expect_prod_two`): the frozen BLOCKS on `Fin t ⊕ Fin (t+1)` with the
   coordinate types `SX` (pairs / hit lengths), via `Equiv.sumPiEquivProdPi`.
5. **(R18) per interval.** On the readout torus a `u`-homogeneous coefficient of degree `k` is at
   most `t₀^k ‖·‖₁` (`norm_aeval_le_of_hom`, `|z| = r_z ≤ 1`); class-`S` names are `O`/`P`
   (`kind_of_S`), their weight is `fore · coef` (`xImp_S`), and the names of an interval summed by
   shape give the (R20) sum `r20S` (`sum_names_le`), so `‖X_a(y)‖ ≤ 2(W + W²) r20S` and the `O` part
   `‖X_a^O(y)‖ ≤ 2 W² r20S` (`norm_aeval_Xa_le`, `norm_XO_le`).
6. **PCENT.** A finite Fubini identity (`sum_prod_agree`, `fubini_cond`) and `RDHyps.pcent` give
   mean zero of every `P` name under the slot-conditional law (`pcent_u`, `mean_coef_P_zero`).
7. **Locality.** On the slot-projected word `wt σ u` the increment `z_a` depends only on the pairs
   inside `a` and the hit at `procTime a` (`Xa_wt_congr`, `zS_wt_congr`, from `locl` clauses 1, 4);
   forecasts and envelopes depend only on `σ` (`fore_wt`, `Wenv_wt`, `Wenv_slots`).
8. **(R21).** `‖E z_a‖ ≤ 2 C₂₀ t₀ ϑ^m W²` (`mean_Z_le`: the trial division cancels against the hit
   probability `≤ q_{m−1}`, the `P` part has mean zero), `E‖z_a‖^e ≤ q (q⁻¹ M)^e` resp. `M^e`
   (`moment_Z_le`), and `q (q⁻¹ M)^e ≤ K_e t₀ e^{−b₀ m} W²` (`num_bound`, with
   `ρ_e = ϑ^e (d/κ)^{e−1} < 1` from `hκϑ` at `e = 2, p₀`); together `block_bound`.
9. **Sum over intervals.** Retained intervals have distinct starts (`sum_retained_le`).
10. **Fibre bound** (`fibre_bound`): BLOCKS, then the one-step POWPROD bound
    `AHPow.expect_one_add_rpow_le` per block, then (R21) and the sum: the conditional `p₀`-moment of
    `S` is `≤ exp(c₁₉(b₀) ∑_{s,m} e^{−b₀ m} W_{s,m}²)` once `C_R t₀ ≤ c₁₉(b₀)`.
11. **RD8** (`rd8_S`): `ε₀` is the `ε₀` of `H_r20_sum` at `θ = thetaW d` (independent of `K`);
    `b₀ = min(−log ϑ, −log ρ₂, −log ρ_{p₀})`; `ξ₀` is that of `H_r20_sum`;
    `t₀S = min(t₂₀, 1, c₁₉(b₀)/(C_R + 1))`; conclude with `RDHyps.r19` at `b₀`.

Reuse: `AHAug.genLaw_eq_post`, `sum_genLaw`, `postW`; `Quadrature.post_sum`, `post_nonneg`;
`AHSchedule.drawLaw_sum_eq_one`, `drawLaw_nonneg`, `admissibleDisjoint_of_subset_retained`,
`SchedInterval.len_pos`, `fits`; `AHRevTable.geom_sum_le_inv_one_sub`; `AHPow.expect_one_add_rpow_le`
(the one-step bound of POWPROD `powprod_pi`); `AHPacket.norm_unitRoot`; `WordsRate.thetaW_pos`;
`ScaleLocal.bareRun_slot` (pattern), `stepHist_zero`, `stepHist_succ`; Mathlib
`Equiv.sumPiEquivProdPi`, `Equiv.arrowProdEquivProdArrow`, `Fintype.prod_sum`,
`Fintype.prod_sum_type`, `Finset.prod_nbij'`, `Finset.sum_fiberwise_of_maps_to`,
`MvPolynomial.eval₂_eq'`, `norm_prod`, `Real.finsetProd_rpow`, `Real.mul_rpow`, `Real.rpow_mul`,
`Real.rpow_sub_one`, `Real.rpow_add'`.
-/

namespace CritFPTAS.AH.N.RD8S

open Finset

/-! ## 1. Slots: the bare run and the bare mask depend only on the slot path -/

section Slots

variable {V : Type} [DecidableEq V] {d m : ℕ}

/-- The chosen slot `π(i)` of a raw letter `ℓ = (π, i)`. -/
def slotL (ℓ : Letter d) : Fin d := ℓ.1 ℓ.2

theorem slotChron_eq_iff {t : ℕ} (w w' : Word d t) :
    (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ↔ ∀ j : Fin t, slotL (w j) = slotL (w' j) := by
  constructor
  · intro h j
    have h1 := h ((Fin.rev j : Fin t) : ℕ)
    have hlt : ((Fin.rev j : Fin t) : ℕ) < t := (Fin.rev j).isLt
    simp only [slotChron, hlt, dite_true, Option.some.injEq, letterAt, Fin.eta, Fin.rev_rev] at h1
    exact h1
  · intro h τ
    unfold slotChron
    split_ifs with hτ
    · simp only [letterAt, Option.some.injEq]
      exact h _
    · rfl

theorem bareRun_slots (P : DirectedProblem V d) : ∀ {t : ℕ} (w w' : Word d t),
    (∀ j, slotL (w j) = slotL (w' j)) → P.bareRun w = P.bareRun w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    simp only [DirectedProblem.bareRun]
    rw [bareRun_slots P (Fin.tail w) (Fin.tail w') (fun j => h j.succ)]
    congr 1
    funext bs
    unfold DirectedProblem.bareStep
    rw [show (w 0).1 (w 0).2 = (w' 0).1 (w' 0).2 from h 0]

theorem bareRun_stepHist_slots (P : DirectedProblem V d) : ∀ {t : ℕ} (w w' : Word d t) (j : Fin t),
    (∀ i, slotL (w i) = slotL (w' i)) →
      P.bareRun (stepHist t w j).2 = P.bareRun (stepHist t w' j).2
  | 0, _, _, j, _ => j.elim0
  | t + 1, w, w', j, h => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [stepHist_zero]
      exact bareRun_slots P _ _ (fun i => h i.succ)
    · simp only [stepHist_succ]
      exact bareRun_stepHist_slots P (Fin.tail w) (Fin.tail w') j' (fun i => h i.succ)

theorem maskBare_slots [Fintype V] (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w w' : Word d t)
    (h : ∀ j, slotL (w j) = slotL (w' j)) : maskBare P n T w = maskBare P n T w' := by
  have hp : ∀ k, pivAt P w k = pivAt P w' k := by
    intro k
    unfold pivAt bareAt
    rw [bareRun_stepHist_slots P w w' _ h]
  unfold maskBare
  simp only [hp]

theorem maskBare_nonneg [Fintype V] (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    0 ≤ maskBare P n T w := by
  unfold maskBare; split_ifs <;> norm_num

/-- The representative word of a slot path: the identity permutation with the slot as position. -/
def repW {t : ℕ} (σ : Fin t → Fin d) : Word d t := fun j => ((1 : Equiv.Perm (Fin d)), σ j)

@[simp] theorem slotL_repW {t : ℕ} (σ : Fin t → Fin d) (j : Fin t) : slotL (repW σ j) = σ j := rfl

end Slots

/-! ## 2. The laws: the slot-conditional pair law, the hit law, the readout hidden law -/

section Laws

variable {d m : ℕ}

theorem genLaw_nonneg' (Qd : Quadrature d m) (ℓ : Letter d) (l : Fin m) : 0 ≤ genLaw Qd ℓ l := by
  rw [genLaw_eq_post]
  exact mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)

/-- The number of raw letters with a given slot is `d!`. -/
theorem card_slot (x : Fin d) :
    ∑ ℓ : Letter d, (if slotL ℓ = x then (1 : ℝ) else 0) = (d.factorial : ℝ) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ π : Equiv.Perm (Fin d), ∑ i, (if slotL (π, i) = x then (1 : ℝ) else 0) = 1 := by
    intro π
    have e : ∀ i, (slotL (π, i) = x) ↔ (i = π.symm x) := fun i => by
      simp only [slotL]
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **SLOTLAW** (P1, binding change (b)): the law of the (raw letter, priority) pair at the departure
of word index `j` given the slot path `σ` — the generative law `genLaw` restricted to the slot `σ j`
and renormalized by `d` (the slot is uniform, `avgL_slot_ind`). -/
noncomputable def piS (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d) (j : Fin t)
    (x : Letter d × Fin m) : ℝ :=
  if slotL x.1 = σ j then (d : ℝ) * genLaw Qd x.1 x.2 else 0

theorem piS_nonneg (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d) (j : Fin t)
    (x : Letter d × Fin m) : 0 ≤ piS Qd σ j x := by
  unfold piS
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (genLaw_nonneg' Qd _ _)
  · exact le_rfl

theorem piS_sum (hd : 1 ≤ d) (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d) (j : Fin t) :
    ∑ x, piS Qd σ j x = 1 := by
  unfold piS
  rw [Fintype.sum_prod_type]
  have e : ∀ ℓ : Letter d, ∑ r : Fin m,
      (if slotL (ℓ, r).1 = σ j then (d : ℝ) * genLaw Qd (ℓ, r).1 (ℓ, r).2 else 0) =
      (d : ℝ) * mass d 1 * (if slotL ℓ = σ j then 1 else 0) := by
    intro ℓ
    dsimp only
    split_ifs
    · rw [← Finset.mul_sum, sum_genLaw Qd hd ℓ]; ring
    · simp
  rw [Finset.sum_congr rfl fun ℓ _ => e ℓ, ← Finset.mul_sum, card_slot]
  unfold mass
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_prod_piS (hd : 1 ≤ d) (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d) :
    ∑ u : Fin t → Letter d × Fin m, ∏ j, piS Qd σ j (u j) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ => piS_sum hd Qd σ j

theorem prod_piS_nonneg (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d)
    (u : Fin t → Letter d × Fin m) : 0 ≤ ∏ j, piS Qd σ j (u j) :=
  Finset.prod_nonneg fun j _ => piS_nonneg Qd σ j (u j)

theorem slot_of_prod_piS_ne (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d)
    {u : Fin t → Letter d × Fin m} (h : ∏ j, piS Qd σ j (u j) ≠ 0) (j : Fin t) :
    slotL (u j).1 = σ j := by
  by_contra hj
  exact h (Finset.prod_eq_zero (Finset.mem_univ j) (by unfold piS; rw [if_neg hj]))

theorem prod_piS_eq (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d) (w : Word d t)
    (ρ : Fin t → Fin m) :
    ∏ j, piS Qd σ j (w j, ρ j) =
      if (∀ j, slotL (w j) = σ j) then (d : ℝ) ^ t * (mass d t * postW Qd w ρ) else 0 := by
  split_ifs with h
  · have e : ∀ j, piS Qd σ j (w j, ρ j) = (d : ℝ) * (mass d 1 * Qd.post ((w j).2 : ℕ) (ρ j)) := by
      intro j
      unfold piS
      rw [if_pos (h j), genLaw_eq_post]
    simp_rw [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold mass postW
    rw [pow_one]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by unfold piS; rw [if_neg hj])

/-- **The slot fibre of the bare law** as a product law: the sum over the histories with slot
path `σ` of `mass · postW · Φ` is `d^{-t}` times the expectation under `∏_j piS σ j`. -/
theorem fib_sum (Qd : Quadrature d m) (hd : 1 ≤ d) {t : ℕ} (σ : Fin t → Fin d)
    (Φ : Word d t → (Fin t → Fin m) → ℝ) :
    ∑ w : Word d t, (if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * Φ w ρ else 0) =
      ((d : ℝ)⁻¹) ^ t * ∑ u : Fin t → Letter d × Fin m,
        (∏ j, piS Qd σ j (u j)) * Φ (fun j => (u j).1) (fun j => (u j).2) := by
  have e1 : ∀ w : Word d t, (if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * Φ w ρ else 0) =
      ∑ ρ : Fin t → Fin m, ((d : ℝ)⁻¹) ^ t * ((∏ j, piS Qd σ j (w j, ρ j)) * Φ w ρ) := by
    intro w
    simp_rw [prod_piS_eq]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    split_ifs with h
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0, one_pow, one_mul]
    · simp
  rw [Finset.sum_congr rfl fun w _ => e1 w, ← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun x => ?_
  rfl

end Laws

section HitLaw

variable {d : ℕ}

theorem qRev_pos (hd : 1 ≤ d) {κ c : ℚ} (hκ : 0 < κ) (hc : 0 < c) (b : ℕ) :
    0 < qRev d κ c b := by
  unfold qRev
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_pos (mul_pos (Rat.cast_pos.2 hc) (pow_pos (Rat.cast_pos.2 hκ) b)) (pow_pos hd' b)

/-- The (R17) masses of the reverse paths of lengths `1..N` sum to at most one (mass condition). -/
theorem sum_qRev_le_one (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, qRev d κ c b ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 : (0 : ℝ) < κ := Rat.cast_pos.2 hκ.1
  have hκ1 : (κ : ℝ) < 1 := by exact_mod_cast hκ.2
  have hc0 : (0 : ℝ) < c := Rat.cast_pos.2 hc.1
  have hc2 : (c : ℝ) * ((d : ℝ) + 1) * κ ≤ (d : ℝ) * (1 - κ) := by exact_mod_cast hc.2
  set r : ℝ := (κ : ℝ) / d with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have e : ∀ b, qRev d κ c b = (c : ℝ) * r ^ b := fun b => by unfold qRev; rw [hr, div_pow]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hg : ∑ k ∈ Finset.range N, r ^ (1 + k) = r * ∑ k ∈ Finset.range N, r ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hg]
  have hgeo := geom_sum_le_inv_one_sub hr0 hr1 N
  have h1r : 0 < 1 - r := by linarith
  calc (c : ℝ) * (r * ∑ k ∈ Finset.range N, r ^ k) ≤ c * (r * (1 / (1 - r))) := by gcongr
    _ ≤ 1 := by
      rw [mul_one_div, ← mul_div_assoc, div_le_one h1r, hr]
      rw [show (c : ℝ) * (κ / d) = c * κ / d by ring, div_le_iff₀ (by linarith)]
      rw [show (1 - (κ : ℝ) / d) * d = d - κ by field_simp]
      nlinarith

theorem revHitLaw_nonneg (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (H τ : ℕ) (b : Fin (H + 1)) :
    0 ≤ revHitLaw d H κ c τ b := by
  unfold revHitLaw
  split_ifs
  · linarith [sum_qRev_le_one hd hκ hc (min τ H)]
  · exact (qRev_pos (by omega) hκ.1 hc.1 _).le
  · exact le_rfl

theorem revHitLaw_le_qRev (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (H τ : ℕ) (b : Fin (H + 1))
    (hb : 1 ≤ (b : ℕ)) : revHitLaw d H κ c τ b ≤ qRev d κ c b := by
  unfold revHitLaw
  rw [if_neg (by omega)]
  split_ifs
  · exact le_rfl
  · exact (qRev_pos (by omega) hκ.1 hc.1 _).le

theorem revHitLaw_sum (H τ : ℕ) {κ c : ℚ} : ∑ b, revHitLaw d H κ c τ b = 1 := by
  rw [Fin.sum_univ_succ]
  have e : ∀ i : Fin H, revHitLaw d H κ c τ i.succ =
      if (i : ℕ) + 1 ≤ τ then qRev d κ c ((i : ℕ) + 1) else 0 := by
    intro i
    unfold revHitLaw
    rw [Fin.val_succ, if_neg (by omega)]
  rw [Finset.sum_congr rfl fun i _ => e i]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ τ then qRev d κ c (i + 1) else 0) H]
  have e2 : ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b' =
      ∑ i ∈ Finset.range H, if i + 1 ≤ τ then qRev d κ c (i + 1) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun b => b - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      omega
    · intro i _
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      congr 1
      omega
  unfold revHitLaw
  simp only [Fin.val_zero, if_true]
  rw [e2]
  ring

end HitLaw

/-! ## 3. The bare expectation decomposed over slot paths; the readout hidden law -/

section Fibre

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- The indicator part of `bareE` (bare simple, bare mask) as a function of the slot path. -/
noncomputable def indS (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (σ : Fin t → Fin d) : ℝ :=
  if (P.bareRun (repW σ)).isSome then maskBare P n T (repW σ) else 0

theorem indS_nonneg (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (σ : Fin t → Fin d) :
    0 ≤ indS P n T σ := by
  unfold indS; split_ifs
  · exact maskBare_nonneg P n T _
  · exact le_rfl

theorem bareE_fiber (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (G : Word d t → (Fin t → Fin m) → ℝ) :
    bareE P Qd n T t G = ∑ σ : Fin t → Fin d, indS P n T σ *
      ∑ w : Word d t, (if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * G w ρ else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold bareE
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : ∀ σ : Fin t → Fin d, (indS P n T σ * if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * G w ρ else 0) =
      if (fun j => slotL (w j)) = σ then indS P n T σ *
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * G w ρ else 0 := by
    intro σ
    by_cases h : (fun j => slotL (w j)) = σ
    · rw [if_pos h, if_pos (fun j => congrFun h j)]
    · rw [if_neg h, if_neg (fun h' => h (funext h')), mul_zero]
  rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hs : ∀ j, slotL (repW (fun j => slotL (w j)) j) = slotL (w j) := fun j => rfl
  unfold indS
  rw [bareRun_slots P _ _ hs, maskBare_slots P n T _ _ hs]
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  · simp

/-- **Conditioning on the bare slot path** (P1): `bareE` is monotone along the slot fibres. -/
theorem bareE_le_of_fiber (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (G G' : Word d t → (Fin t → Fin m) → ℝ)
    (h : ∀ σ : Fin t → Fin d,
      (∑ w : Word d t, if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * G w ρ else 0) ≤
      ∑ w : Word d t, if (∀ j, slotL (w j) = σ j) then
        ∑ ρ : Fin t → Fin m, mass d t * postW Qd w ρ * G' w ρ else 0) :
    bareE P Qd n T t G ≤ bareE P Qd n T t G' := by
  rw [bareE_fiber, bareE_fiber]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (indS_nonneg P n T σ)

end Fibre

section HLaw

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

theorem hLaw_nonneg (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hWp : ∀ k, 0 ≤ 𝓜.Wp k) (hoth : ∀ o, 0 ≤ 𝓜.othLaw o) (h : 𝓜.Hd) : 0 ≤ 𝓜.hLaw ξ h := by
  unfold RDModel.hLaw
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (by positivity)) (hoth _)
  · exact Finset.prod_nonneg fun τ _ => drawLaw_nonneg hξ0 hξ1 H _
  · exact Finset.prod_nonneg fun τ _ => hWp _

theorem hLaw_sum (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (hWp : ∑ k, 𝓜.Wp k = 1)
    (hm : 𝓜.mξ ≠ 0) (hoth : ∑ o, 𝓜.othLaw o = 1) : ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h = 1 := by
  unfold RDModel.hLaw RDModel.Hd RHidT
  simp only [Fintype.sum_prod_type]
  have h1 : ∑ x : Fin (t + 1) → Draw H, ∏ τ, drawLaw ξ H (x τ) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun τ _ => drawLaw_sum_eq_one ξ H
  have h2 : ∑ x : Fin (t + 1) → Fin 𝓜.WK, ∏ τ, 𝓜.Wp (x τ) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun τ _ => hWp
  have h3 : ∑ _x : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hm), one_pow]
  calc _ = ∑ x : Fin (t + 1) → Draw H, ∑ y : Fin (t + 1) → Fin 𝓜.WK,
        ∑ z : 𝓜.Name → Fin 𝓜.mξ, ∑ o : 𝓜.Oth,
          (∏ τ, drawLaw ξ H (x τ)) * (∏ τ, 𝓜.Wp (y τ)) *
            ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw o := rfl
    _ = ∑ x : Fin (t + 1) → Draw H, ∑ y : Fin (t + 1) → Fin 𝓜.WK,
        ∑ _z : 𝓜.Name → Fin 𝓜.mξ,
          (∏ τ, drawLaw ξ H (x τ)) * (∏ τ, 𝓜.Wp (y τ)) *
            ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, hoth, mul_one]
    _ = ∑ x : Fin (t + 1) → Draw H, ∑ y : Fin (t + 1) → Fin 𝓜.WK,
          (∏ τ, drawLaw ξ H (x τ)) * (∏ τ, 𝓜.Wp (y τ)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, h3, mul_one]
    _ = ∑ x : Fin (t + 1) → Draw H, ∏ τ, drawLaw ξ H (x τ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, h2, mul_one]
    _ = 1 := h1

end HLaw

/-! ## 4. BLOCKS on a two-family product space (pairs at departures, hits at times) -/

section Blocks

/-- The coordinate types of a two-family product experiment: `α` at the `n₁` coordinates of the
first family (the (letter, priority) pairs), `β` at the `n₂` coordinates of the second (the hit
lengths). -/
def SX (α β : Type) (n₁ n₂ : ℕ) : Fin n₁ ⊕ Fin n₂ → Type := Sum.elim (fun _ => α) (fun _ => β)

instance SX.fintype (α β : Type) [Fintype α] [Fintype β] (n₁ n₂ : ℕ) :
    ∀ i, Fintype (SX α β n₁ n₂ i)
  | .inl _ => (inferInstance : Fintype α)
  | .inr _ => (inferInstance : Fintype β)

/-- The coordinate laws of the two-family experiment. -/
def SXlaw {α β : Type} {n₁ n₂ : ℕ} (π₁ : Fin n₁ → α → ℝ) (π₂ : Fin n₂ → β → ℝ) :
    (i : Fin n₁ ⊕ Fin n₂) → SX α β n₁ n₂ i → ℝ
  | .inl j => π₁ j
  | .inr τ => π₂ τ

/-- The frozen statement of BLOCKS (`AHRDNodes.lean:93`, `expect_prod_blocks`) at `Type`. -/
def BlocksStmt : Prop :=
  ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
    (_hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (_hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (G : A → (∀ i, X i) → ℝ) (_hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω'),
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
      ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω

/-- **BLOCKS on two families** (from the frozen BLOCKS via `Equiv.sumPiEquivProdPi`): under the
product law `∏_j π₁ j ⊗ ∏_τ π₂ τ`, functions of pairwise disjoint blocks `(J a, K a)` are
independent. -/
theorem expect_prod_two (H_epb : BlocksStmt)
    {α β : Type} [Fintype α] [Fintype β] {n₁ n₂ : ℕ} (π₁ : Fin n₁ → α → ℝ)
    (π₂ : Fin n₂ → β → ℝ) (h₁ : ∀ j, ∑ x, π₁ j x = 1) (h₂ : ∀ τ, ∑ x, π₂ τ x = 1)
    {A : Type} [Fintype A] [DecidableEq A] (J : A → Finset (Fin n₁)) (K : A → Finset (Fin n₂))
    (hJ : ∀ a b, a ≠ b → Disjoint (J a) (J b)) (hK : ∀ a b, a ≠ b → Disjoint (K a) (K b))
    (G : A → (Fin n₁ → α) → (Fin n₂ → β) → ℝ)
    (hG : ∀ a u v u' v', (∀ j ∈ J a, u j = u' j) → (∀ τ ∈ K a, v τ = v' τ) →
      G a u v = G a u' v') :
    ∑ x : (Fin n₁ → α) × (Fin n₂ → β),
        ((∏ j, π₁ j (x.1 j)) * ∏ τ, π₂ τ (x.2 τ)) * ∏ a, G a x.1 x.2 =
      ∏ a, ∑ x : (Fin n₁ → α) × (Fin n₂ → β),
        ((∏ j, π₁ j (x.1 j)) * ∏ τ, π₂ τ (x.2 τ)) * G a x.1 x.2 := by
  classical
  let e : (∀ i, SX α β n₁ n₂ i) ≃ (Fin n₁ → α) × (Fin n₂ → β) :=
    Equiv.sumPiEquivProdPi (SX α β n₁ n₂)
  have hπ : ∀ ω : (∀ i, SX α β n₁ n₂ i), ∏ i, SXlaw π₁ π₂ i (ω i) =
      (∏ j, π₁ j ((e ω).1 j)) * ∏ τ, π₂ τ ((e ω).2 τ) := by
    intro ω
    rw [Fintype.prod_sum_type]
    rfl
  have conv : ∀ F : (Fin n₁ → α) × (Fin n₂ → β) → ℝ,
      ∑ x : (Fin n₁ → α) × (Fin n₂ → β), F x = ∑ ω : (∀ i, SX α β n₁ n₂ i), F (e ω) :=
    fun F => (Fintype.sum_equiv e (fun ω => F (e ω)) F (fun _ => rfl)).symm
  have hπ1 : ∀ i, ∑ x, SXlaw π₁ π₂ i x = 1 := by
    intro i
    cases i with
    | inl j => exact h₁ j
    | inr τ => exact h₂ τ
  let I : A → Finset (Fin n₁ ⊕ Fin n₂) := fun a => (J a).disjSum (K a)
  have hI : ∀ a b, a ≠ b → Disjoint (I a) (I b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i hia hib
    cases i with
    | inl j =>
      simp only [I, Finset.inl_mem_disjSum] at hia hib
      exact Finset.disjoint_left.1 (hJ a b hab) hia hib
    | inr τ =>
      simp only [I, Finset.inr_mem_disjSum] at hia hib
      exact Finset.disjoint_left.1 (hK a b hab) hia hib
  have key := H_epb (X := SX α β n₁ n₂) (SXlaw π₁ π₂) hπ1 I hI
    (fun a ω => G a (e ω).1 (e ω).2) (by
      intro a ω ω' h
      refine hG a _ _ _ _ (fun j hj => h (Sum.inl j) ?_) (fun τ hτ => h (Sum.inr τ) ?_)
      · simp only [I, Finset.inl_mem_disjSum]; exact hj
      · simp only [I, Finset.inr_mem_disjSum]; exact hτ)
  rw [conv]
  simp_rw [← hπ]
  rw [key]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [conv]
  simp_rw [← hπ]

end Blocks

/-! ## 5. Torus evaluation, names of class `S`, and the (R18) sum per interval -/

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- On the readout torus, a polynomial `u`-homogeneous of degree `k` without `v`, `e` has value at
most `t₀^k` times its coefficient `ℓ¹` norm (`|z| = r_z ≤ 1`). -/
theorem norm_aeval_le_of_hom {p : RPol} {k : ℕ}
    (hp : ∀ μ ∈ p.support, uDeg μ = k ∧ μ 4 = 0 ∧ μ 5 = 0)
    {t₀ rz rv re : ℝ} (ht₀ : 0 ≤ t₀) (hrz : rz ≤ 1) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ rz rv re) :
    ‖MvPolynomial.aeval y p‖ ≤ t₀ ^ k * l1Norm p := by
  obtain ⟨hu, h3, -, -⟩ := hy
  have hrz0 : 0 ≤ rz := h3 ▸ norm_nonneg _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', l1Norm, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_prod]
  simp only [norm_pow]
  rw [Fin.prod_univ_six]
  obtain ⟨h1, h4, h5⟩ := hp μ hμ
  rw [hu 0 (by norm_num), hu 1 (by norm_num), hu 2 (by norm_num), h3, h4, h5, pow_zero, pow_zero,
    mul_one, mul_one, ← pow_add, ← pow_add]
  have hk : μ 0 + μ 1 + μ 2 = k := h1
  rw [show ((0 : Fin 6) : Fin 6) = 0 from rfl] at hk
  rw [hk]
  exact mul_le_of_le_one_right (pow_nonneg ht₀ _) (pow_le_one₀ hrz0 hrz)

variable (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

theorem mem_namesOf {a : SchedInterval (t + 1) H} {nm : 𝓜.Name} :
    nm ∈ 𝓜.namesOf a ↔ 𝓜.nIv nm = some a := by
  simp [RDModel.namesOf]

variable {𝓜} {hd : 2 ≤ d} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ}
  {R : ℕ}

/-- Names of a class-`S` interval are of kind `O` or `P` (`RDHyps.names`). -/
theorem kind_of_S (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) {nm : 𝓜.Name} (hn : 𝓜.nIv nm = some a) :
    𝓜.nKind nm = NKind.O ∨ 𝓜.nKind nm = NKind.P := by
  have hiff := ((hH.names nm).1 a hn).2.2.1
  cases hk : 𝓜.nKind nm with
  | O => exact Or.inl rfl
  | P => exact Or.inr rfl
  | D x =>
    exfalso
    have := hiff.2 ⟨x, hk⟩
    rw [ha] at this
    exact Bool.false_ne_true this

/-- The weight of a class-`S` name factors into its forecast and its static coefficient
(`RDHyps.xsplit`). -/
theorem xImp_S (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) {nm : 𝓜.Name} (hn : 𝓜.nIv nm = some a)
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) :
    𝓜.xImp w ρ η nm = MvPolynomial.C (𝓜.fore w nm) * 𝓜.coef w ρ η nm :=
  (hH.xsplit w ρ η nm).2 (kind_of_S hH ha hn)

/-- The torus value of `X_a` for a class-`S` interval. -/
theorem aeval_Xa_S (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) :
    MvPolynomial.aeval y (𝓜.Xa w ρ η h a) = ∑ nm ∈ 𝓜.namesOf a,
      𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm) := by
  unfold RDModel.Xa
  rw [map_sum]
  refine Finset.sum_congr rfl fun nm hnm => ?_
  rw [xImp_S hH ha ((mem_namesOf 𝓜).1 hnm) w ρ η]
  simp only [map_mul, map_add, map_one, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- **(R18) summed over the names of an interval** (`r18` with `kd = none` grouped by shape). -/
theorem sum_names_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∑ nm ∈ 𝓜.namesOf a, t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) ≤
      ∑ x ∈ (𝓜.namesOf a).image 𝓜.nShape, (K.Cε * t₀) ^ x.1 *
        Real.exp (ε * ((a.len : ℝ) + x.2.1 + x.2.2)) * thetaW d ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := 𝓜.nShape)
    (t := (𝓜.namesOf a).image 𝓜.nShape) (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_le_sum fun x _ => ?_
  have e1 : ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nShape nm = x),
      t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) =
      t₀ ^ x.1 * ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nShape nm = x ∧
        (𝓜.nKind nm = NKind.O ∨ 𝓜.nKind nm = NKind.P)), l1Norm (𝓜.coef w ρ η nm) := by
    rw [Finset.mul_sum]
    have hf : (𝓜.namesOf a).filter (fun nm => 𝓜.nShape nm = x ∧
        (𝓜.nKind nm = NKind.O ∨ 𝓜.nKind nm = NKind.P)) =
        (𝓜.namesOf a).filter (fun nm => 𝓜.nShape nm = x) := by
      refine Finset.filter_congr fun nm hnm => ?_
      exact ⟨fun h => h.1, fun h => ⟨h, kind_of_S hH ha ((mem_namesOf 𝓜).1 hnm)⟩⟩
    rw [hf]
    refine Finset.sum_congr rfl fun nm hnm => ?_
    rw [(Finset.mem_filter.1 hnm).2]
  rw [e1]
  have h18 := hH.r18 w ρ η a x.1 x.2.1 x.2.2 none
  have hx : ((x.1, x.2.1, x.2.2) : ℕ × ℕ × ℕ) = x := rfl
  simp only [hx] at h18
  calc t₀ ^ x.1 * ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nShape nm = x ∧
        (𝓜.nKind nm = NKind.O ∨ 𝓜.nKind nm = NKind.P)), l1Norm (𝓜.coef w ρ η nm)
      ≤ t₀ ^ x.1 * (K.Cε ^ x.1 * Real.exp (ε * ((a.len : ℝ) + x.2.1 + x.2.2)) *
          thetaW d ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹) :=
        mul_le_mul_of_nonneg_left h18 (pow_nonneg ht₀ _)
    _ = (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((a.len : ℝ) + x.2.1 + x.2.2)) * thetaW d ^ x.2.1 *
          ((d : ℝ) ^ x.2.2)⁻¹ := by rw [mul_pow]; ring


/-- The (R20) sum of the (R18) bounds over the shapes of the names of an interval. -/
noncomputable def r20S (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε t₀ : ℝ)
    (a : SchedInterval (t + 1) H) : ℝ :=
  ∑ x ∈ (𝓜.namesOf a).image 𝓜.nShape, (K.Cε * t₀) ^ x.1 *
    Real.exp (ε * ((a.len : ℝ) + x.2.1 + x.2.2)) * thetaW d ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹

theorem norm_one_add_ξof_le (h : 𝓜.Hd) (nm : 𝓜.Name) : ‖1 + 𝓜.ξof h nm‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, RDModel.ξof, norm_unitRoot]
  norm_num

/-- Per name: `‖fore · coef(y) · (1 + ξ)‖ ≤ 2 ‖fore‖ t₀^k ‖coef‖₁` on the torus. -/
theorem norm_name_term_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (nm : 𝓜.Name) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ} (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B))
    (hrz : K.rz B ≤ 1) :
    ‖𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)‖ ≤
      2 * ‖𝓜.fore w nm‖ * (t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm)) := by
  rw [norm_mul, norm_mul]
  have h1 := norm_aeval_le_of_hom (hH.r18hom w ρ η nm) ht₀ hrz hy
  have h2 := norm_one_add_ξof_le h nm
  have h3 : 0 ≤ t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) :=
    (norm_nonneg _).trans h1
  calc ‖𝓜.fore w nm‖ * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖ * ‖1 + 𝓜.ξof h nm‖
      ≤ ‖𝓜.fore w nm‖ * (t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm)) * 2 := by
        gcongr
    _ = _ := by ring

/-- **Uniform bound on `X_a`** (class `S`): `‖X_a(y)‖ ≤ 2(W + W²) · (R20 sum)`. -/
theorem norm_aeval_Xa_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) :
    ‖MvPolynomial.aeval y (𝓜.Xa w ρ η h a)‖ ≤
      2 * (𝓜.Wenv w a.start a.len + 𝓜.Wenv w a.start a.len ^ 2) * r20S 𝓜 K ε t₀ a := by
  rw [aeval_Xa_S hH ha]
  set W := 𝓜.Wenv w a.start a.len with hW
  have hW0 : 0 ≤ W := (hH.envBd w _ _).1
  refine (norm_sum_le _ _).trans ?_
  calc ∑ nm ∈ 𝓜.namesOf a,
        ‖𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)‖
      ≤ ∑ nm ∈ 𝓜.namesOf a, 2 * (W + W ^ 2) *
          (t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm)) := by
        refine Finset.sum_le_sum fun nm hnm => (norm_name_term_le hH w ρ η h nm ht₀ hy hrz).trans ?_
        have hn := (mem_namesOf 𝓜).1 hnm
        have hf : ‖𝓜.fore w nm‖ ≤ W + W ^ 2 := by
          rcases kind_of_S hH ha hn with hk | hk
          · have := ((hH.fore w nm a hn).2 hk); nlinarith
          · have := ((hH.fore w nm a hn).1 hk); nlinarith
        have h3 : 0 ≤ t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) :=
          (norm_nonneg _).trans (norm_aeval_le_of_hom (hH.r18hom w ρ η nm) ht₀ hrz hy)
        gcongr
    _ = 2 * (W + W ^ 2) * ∑ nm ∈ 𝓜.namesOf a, t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (W + W ^ 2) * r20S 𝓜 K ε t₀ a :=
        mul_le_mul_of_nonneg_left (sum_names_le hH ha w ρ η ht₀) (by positivity)

/-- The `O` part of `X_a` (class `S`). -/
noncomputable def XO (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (a : SchedInterval (t + 1) H) (y : Fin 6 → ℂ) : ℂ :=
  ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.O),
    𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)

/-- The `O` part of `X_a` carries the square of the envelope: `‖X_a^O(y)‖ ≤ 2 W² · (R20 sum)`. -/
theorem norm_XO_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) :
    ‖XO 𝓜 w ρ η h a y‖ ≤ 2 * 𝓜.Wenv w a.start a.len ^ 2 * r20S 𝓜 K ε t₀ a := by
  unfold XO
  set W := 𝓜.Wenv w a.start a.len with hW
  have hnn : ∀ nm, 0 ≤ t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) := fun nm =>
    (norm_nonneg _).trans (norm_aeval_le_of_hom (hH.r18hom w ρ η nm) ht₀ hrz hy)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.O),
        ‖𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)‖
      ≤ ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.O), 2 * W ^ 2 *
          (t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm)) := by
        refine Finset.sum_le_sum fun nm hnm => (norm_name_term_le hH w ρ η h nm ht₀ hy hrz).trans ?_
        obtain ⟨hnm1, hk⟩ := Finset.mem_filter.1 hnm
        have hf : ‖𝓜.fore w nm‖ ≤ W ^ 2 := (hH.fore w nm a ((mem_namesOf 𝓜).1 hnm1)).2 hk
        have := hnn nm
        gcongr
    _ ≤ ∑ nm ∈ 𝓜.namesOf a, 2 * W ^ 2 * (t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun nm _ _ => mul_nonneg (by positivity) (hnn nm))
    _ = 2 * W ^ 2 * ∑ nm ∈ 𝓜.namesOf a, t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * W ^ 2 * r20S 𝓜 K ε t₀ a :=
        mul_le_mul_of_nonneg_left (sum_names_le hH ha w ρ η ht₀) (by positivity)

/-- The `P` part of `X_a`. -/
noncomputable def XP (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (a : SchedInterval (t + 1) H) (y : Fin 6 → ℂ) : ℂ :=
  ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => ¬ 𝓜.nKind nm = NKind.O),
    𝓜.fore w nm * MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)

theorem aeval_Xa_split (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) :
    MvPolynomial.aeval y (𝓜.Xa w ρ η h a) = XO 𝓜 w ρ η h a y + XP 𝓜 w ρ η h a y := by
  rw [aeval_Xa_S hH ha, XO, XP, Finset.sum_filter_add_sum_filter_not]

end Model

/-! ## 6. PCENT: the `P` names have mean zero under the slot-conditional law -/

section Fubini

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Marginal of a product law on the coordinates outside `S`. -/
theorem sum_prod_agree (π : Fin n → α → ℝ) (h1 : ∀ j, ∑ x, π j x = 1) (S : Finset (Fin n))
    (u' : Fin n → α) :
    ∑ u : Fin n → α, (if ∀ j ∉ S, u j = u' j then ∏ j, π j (u j) else 0) =
      ∏ j ∈ Finset.univ.filter (fun j => j ∉ S), π j (u' j) := by
  classical
  let g : ∀ _ : Fin n, α → ℝ := fun j x => if j ∈ S then π j x else (if x = u' j then π j x else 0)
  have hg : ∀ u : Fin n → α, ∏ j, g j (u j) =
      if ∀ j ∉ S, u j = u' j then ∏ j, π j (u j) else 0 := by
    intro u
    split_ifs with h
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [g]
      by_cases hj : j ∈ S
      · rw [if_pos hj]
      · rw [if_neg hj, if_pos (h j hj)]
    · obtain ⟨j, hj, hne⟩ : ∃ j, j ∉ S ∧ u j ≠ u' j := by
        by_contra hc
        exact h fun j hj => by_contra fun hne => hc ⟨j, hj, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [g, if_neg hj, if_neg hne])
  have hs : ∀ j, ∑ x, g j x = if j ∈ S then 1 else π j (u' j) := by
    intro j
    simp only [g]
    by_cases hj : j ∈ S
    · simp only [if_pos hj]; exact h1 j
    · simp only [if_neg hj]; rw [Finset.sum_ite_eq']; simp
  rw [← Finset.sum_congr rfl fun u _ => hg u, ← Fintype.prod_sum]
  simp only [hs]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]

/-- **Conditioning on the coordinates outside `S`** (a finite Fubini identity). -/
theorem fubini_cond (π : Fin n → α → ℝ) (h1 : ∀ j, ∑ x, π j x = 1) (S : Finset (Fin n))
    (f : (Fin n → α) → ℂ) :
    ∑ u : Fin n → α, ((∏ j, π j (u j) : ℝ) : ℂ) * f u =
      ∑ u : Fin n → α, ((∏ j, π j (u j) : ℝ) : ℂ) *
        ∑ u' : Fin n → α,
          (if ∀ j ∉ S, u' j = u j then ((∏ j ∈ S, π j (u' j) : ℝ) : ℂ) * f u' else 0) := by
  classical
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have e : ∀ u : Fin n → α, ((∏ j, π j (u j) : ℝ) : ℂ) *
      (if ∀ j ∉ S, u' j = u j then ((∏ j ∈ S, π j (u' j) : ℝ) : ℂ) * f u' else 0) =
      (((if ∀ j ∉ S, u j = u' j then ∏ j, π j (u j) else 0 : ℝ)) : ℂ) *
        (((∏ j ∈ S, π j (u' j) : ℝ) : ℂ) * f u') := by
    intro u
    by_cases h : ∀ j ∉ S, u j = u' j
    · rw [if_pos (fun j hj => (h j hj).symm), if_pos h]
    · rw [if_neg (fun h' => h (fun j hj => (h' j hj).symm)), if_neg h]
      simp
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_prod_agree π h1 S u', ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
  congr 2
  ext j
  simp

end Fubini

/-- `if_pos` with the decidability instance unified rather than synthesized (the `if`s of
`RDHyps` are elaborated under `open Classical`). -/
theorem ite_pos' {α : Sort*} {p : Prop} {inst : Decidable p} (hp : p) (x y : α) :
    @ite α p inst x y = x := @if_pos p inst hp α x y

theorem ite_neg' {α : Sort*} {p : Prop} {inst : Decidable p} (hp : ¬ p) (x y : α) :
    @ite α p inst x y = y := @if_neg p inst hp α x y

/-! ## 7. The slot-projected word; PCENT in product form; locality of the increments -/

section Proj

variable {d m : ℕ}

/-- The word of a pair vector projected onto the slot fibre `σ` (off the fibre the letter is the
representative `(1, σ j)`), so that it always has slot path `σ`; on the fibre it is the word itself. -/
def wt {t : ℕ} (σ : Fin t → Fin d) (u : Fin t → Letter d × Fin m) : Word d t :=
  fun j => if slotL (u j).1 = σ j then (u j).1 else ((1 : Equiv.Perm (Fin d)), σ j)

/-- The priorities of a pair vector. -/
def rh {t : ℕ} (u : Fin t → Letter d × Fin m) : Fin t → Fin m := fun j => (u j).2

theorem rh_eq {t : ℕ} (u : Fin t → Letter d × Fin m) : rh u = fun j => (u j).2 := rfl

theorem slotL_wt {t : ℕ} (σ : Fin t → Fin d) (u : Fin t → Letter d × Fin m) (j : Fin t) :
    slotL (wt σ u j) = σ j := by
  unfold wt
  split_ifs with h
  · exact h
  · rfl

theorem wt_eq_of_ne (Qd : Quadrature d m) {t : ℕ} (σ : Fin t → Fin d)
    {u : Fin t → Letter d × Fin m} (h : ∏ j, piS Qd σ j (u j) ≠ 0) :
    wt σ u = fun j => (u j).1 := by
  funext j
  unfold wt
  rw [if_pos (slot_of_prod_piS_ne Qd σ h j)]

theorem slotChron_wt {t : ℕ} (σ : Fin t → Fin d) (u u' : Fin t → Letter d × Fin m) (τ : ℕ) :
    slotChron (wt σ u) τ = slotChron (wt σ u') τ :=
  (slotChron_eq_iff _ _).2 (fun j => by rw [slotL_wt, slotL_wt]) τ

theorem slotChron_wt_repW {t : ℕ} (σ : Fin t → Fin d) (u : Fin t → Letter d × Fin m) (τ : ℕ) :
    slotChron (wt σ u) τ = slotChron (repW σ) τ :=
  (slotChron_eq_iff _ _).2 (fun j => by rw [slotL_wt, slotL_repW]) τ

/-- The word indices of the departures inside the interval `a` (chronological time `rev j`). -/
def Sa {t H : ℕ} (a : SchedInterval (t + 1) H) : Finset (Fin t) :=
  Finset.univ.filter fun j => ((Fin.rev j : Fin t) : ℕ) ∈ a.times

end Proj

section ModelP

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  {𝓜 : RDModel P Qd t H Qlen r₁ κ c B} {hd : 2 ≤ d} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
  {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **PCENT in product form**: for a `P` name of the interval `a` and a pair vector `u` on the
slot fibre `σ`, the average of the coefficient over the in-interval pairs (law `∏_{j ∈ Sa a} piS`),
the other pairs fixed, vanishes (`RDHyps.pcent`). -/
theorem pcent_u (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} {nm : 𝓜.Name} (hn : 𝓜.nIv nm = some a)
    (hP : 𝓜.nKind nm = NKind.P) (σ : Fin t → Fin d) (η : 𝓜.ΦHid) (y : Fin 6 → ℂ)
    (u : Fin t → Letter d × Fin m) (hu : ∀ j, slotL (u j).1 = σ j) :
    ∑ u' : Fin t → Letter d × Fin m, (if ∀ j ∉ Sa a, u' j = u j then
      ((∏ j ∈ Sa a, piS Qd σ j (u' j) : ℝ) : ℂ) *
        MvPolynomial.aeval y (𝓜.coef (fun j => (u' j).1) (rh u') η nm) else 0) = 0 := by
  have hp := congrArg (MvPolynomial.aeval y) (hH.pcent nm a hn hP (fun j => (u j).1) (rh u) η)
  rw [map_zero, map_sum] at hp
  simp_rw [map_sum, map_smul, smul_eq_mul] at hp
  -- the in-interval reindexing `k ↦ rev k` of the product
  have hprod : ∀ (w' : Word d t) (ρ' : Fin t → Fin m), (∀ j ∈ Sa a, slotL (w' j) = σ j) →
      (∏ k ∈ Finset.univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
        (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k))) =
      ∏ j ∈ Sa a, piS Qd σ j (w' j, ρ' j) := by
    intro w' ρ' hA1
    refine Finset.prod_nbij' Fin.rev Fin.rev ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
      exact hk
    · intro j hj
      simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · intro k _; exact Fin.rev_rev k
    · intro j _; exact Fin.rev_rev j
    · intro k hk
      have hk' : Fin.rev k ∈ Sa a := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
        exact hk
      unfold piS
      rw [if_pos (hA1 _ hk')]
      rfl
  -- the outside-the-interval agreement is the second condition of PCENT
  have hagree : ∀ (w' : Word d t) (ρ' : Fin t → Fin m), (∀ k : Fin t, (k : ℕ) ∉ a.times →
      letterAt (fun j => (u j).1) k = letterAt w' k ∧ rh u (Fin.rev k) = ρ' (Fin.rev k)) ↔
      ∀ j ∉ Sa a, (w' j, ρ' j) = u j := by
    intro w' ρ'
    constructor
    · intro h2 j hj
      have hk : ((Fin.rev j : Fin t) : ℕ) ∉ a.times := by
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
      have := h2 (Fin.rev j) hk
      simp only [letterAt, rh, Fin.rev_rev] at this
      exact Prod.ext this.1.symm this.2.symm
    · intro hA k hk
      have hk' : Fin.rev k ∉ Sa a := by
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
        exact hk
      have := hA _ hk'
      simp only [letterAt, rh]
      rw [← this]
      exact ⟨rfl, rfl⟩
  have hp2 : ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if ∀ j ∉ Sa a, (w' j, ρ' j) = u j then ((∏ j ∈ Sa a, piS Qd σ j (w' j, ρ' j) : ℝ) : ℂ) *
        MvPolynomial.aeval y (𝓜.coef w' ρ' η nm) else 0) = 0 := by
    refine Eq.trans ?_ hp
    refine Finset.sum_congr rfl fun w' _ => ?_
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    by_cases hC : (∀ τ : ℕ, slotChron (fun j => (u j).1) τ = slotChron w' τ) ∧
        ∀ k : Fin t, (k : ℕ) ∉ a.times →
          letterAt (fun j => (u j).1) k = letterAt w' k ∧ rh u (Fin.rev k) = ρ' (Fin.rev k)
    · rw [ite_pos' hC]
      obtain ⟨hC1, hC2⟩ := hC
      have hA := (hagree w' ρ').1 hC2
      have hA1 : ∀ j ∈ Sa a, slotL (w' j) = σ j := by
        intro j _
        rw [← (slotChron_eq_iff _ _).1 hC1 j, hu j]
      rw [if_pos hA, hprod w' ρ' hA1]
    · rw [ite_neg' hC]
      by_cases hA : ∀ j ∉ Sa a, (w' j, ρ' j) = u j
      · rw [if_pos hA]
        have hC1 : ¬ ∀ τ : ℕ, slotChron (fun j => (u j).1) τ = slotChron w' τ :=
          fun h1 => hC ⟨h1, (hagree w' ρ').2 hA⟩
        obtain ⟨j₀, hne⟩ : ∃ j, slotL (u j).1 ≠ slotL (w' j) := by
          by_contra hc
          exact hC1 ((slotChron_eq_iff _ _).2 fun j => by_contra fun hne => hc ⟨j, hne⟩)
        have hj₀ : j₀ ∈ Sa a := by
          by_contra hj
          exact hne (by rw [← hA j₀ hj])
        have hz : piS Qd σ j₀ (w' j₀, ρ' j₀) = 0 := by
          unfold piS
          rw [if_neg (by rw [← hu j₀]; exact fun h => hne h.symm)]
        rw [Finset.prod_eq_zero hj₀ hz]
        simp
      · rw [if_neg hA, zero_mul]
  refine Eq.trans ?_ hp2
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun x => rfl).symm

/-- **The `P` names have mean zero** under the slot-conditional law (from `pcent_u` and
`fubini_cond`). -/
theorem mean_coef_P_zero (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} {nm : 𝓜.Name} (hn : 𝓜.nIv nm = some a)
    (hP : 𝓜.nKind nm = NKind.P) (σ : Fin t → Fin d) (η : 𝓜.ΦHid) (y : Fin 6 → ℂ) :
    ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
      MvPolynomial.aeval y (𝓜.coef (wt σ u) (rh u) η nm) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have e : ∀ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
      MvPolynomial.aeval y (𝓜.coef (wt σ u) (rh u) η nm) =
      ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
        MvPolynomial.aeval y (𝓜.coef (fun j => (u j).1) (rh u) η nm) := by
    intro u
    by_cases h0 : ∏ j, piS Qd σ j (u j) = 0
    · rw [h0]; simp
    · rw [wt_eq_of_ne Qd σ h0]
  rw [Finset.sum_congr rfl fun u _ => e u,
    fubini_cond (piS Qd σ) (piS_sum hd1 Qd σ) (Sa a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h0 : ∏ j, piS Qd σ j (u j) = 0
  · rw [h0]; simp
  · rw [pcent_u hH hn hP σ η y u (slot_of_prod_piS_ne Qd σ h0), mul_zero]

theorem fore_wt (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (σ : Fin t → Fin d)
    (u : Fin t → Letter d × Fin m) (η : 𝓜.ΦHid) (nm : 𝓜.Name) :
    𝓜.fore (wt σ u) nm = 𝓜.fore (repW σ) nm :=
  (hH.locl (wt σ u) (repW σ) (rh u) (rh u) η).1 (slotChron_wt_repW σ u) nm

theorem Wenv_wt (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (σ : Fin t → Fin d)
    (u : Fin t → Letter d × Fin m) (η : 𝓜.ΦHid) (s' m' : ℕ) :
    𝓜.Wenv (wt σ u) s' m' = 𝓜.Wenv (repW σ) s' m' :=
  (hH.locl (wt σ u) (repW σ) (rh u) (rh u) η).2.1 (slotChron_wt_repW σ u) s' m'

theorem Wenv_slots (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (σ : Fin t → Fin d)
    (w : Word d t) (hw : ∀ j, slotL (w j) = σ j) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (s' m' : ℕ) :
    𝓜.Wenv w s' m' = 𝓜.Wenv (repW σ) s' m' :=
  (hH.locl w (repW σ) ρ ρ η).2.1 ((slotChron_eq_iff _ _).2 fun j => by rw [hw, slotL_repW]) s' m'

/-- **Locality of `X_a`** (class `S`, `RDHyps.locl`): on the projected word it depends on the pair
vector only through the pairs inside the interval. -/
theorem Xa_wt_congr (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {u u' : Fin t → Letter d × Fin m} (huu : ∀ j ∈ Sa a, u j = u' j) :
    𝓜.Xa (wt σ u) (rh u) η h a = 𝓜.Xa (wt σ u') (rh u') η h a := by
  unfold RDModel.Xa
  refine Finset.sum_congr rfl fun nm hnm => ?_
  have hn := (mem_namesOf 𝓜).1 hnm
  rw [xImp_S hH ha hn, xImp_S hH ha hn]
  have hl := hH.locl (wt σ u) (wt σ u') (rh u) (rh u') η
  rw [hl.1 (slotChron_wt σ u u') nm]
  rw [hl.2.2.2.1 nm a hn ha (slotChron_wt σ u u') (fun k hk => ?_)]
  have hk' : Fin.rev k ∈ Sa a := by
    simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    exact hk
  have := huu _ hk'
  refine ⟨?_, ?_⟩
  · simp only [letterAt, wt, this]
  · simp only [rh, this]

theorem zS_wt_congr (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {u u' : Fin t → Letter d × Fin m} {v v' : Fin (t + 1) → Fin (H + 1)}
    (huu : ∀ j ∈ Sa a, u j = u' j) (hv : v (procTime a) = v' (procTime a)) :
    𝓜.zS ξ (wt σ u) (rh u) η h v a = 𝓜.zS ξ (wt σ u') (rh u') η h v' a := by
  unfold RDModel.zS
  rw [Xa_wt_congr hH ha σ η h huu, hv]

end ModelP

/-! ## 8. The bare readout experiment at a fixed slot path: per-interval moments (R21) -/

section Experiment

/-- Product sums over a two-factor space factor (complex form). -/
theorem sum_prod_mul_C {α β : Type} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ) (f : α → ℂ)
    (g : β → ℂ) :
    ∑ x : α × β, ((p x.1 * q x.2 : ℝ) : ℂ) * (f x.1 * g x.2) =
      (∑ a, (p a : ℂ) * f a) * ∑ b, (q b : ℂ) * g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Product sums over a two-factor space factor (real form). -/
theorem sum_prod_mul_R {α β : Type} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ) (f : α → ℝ)
    (g : β → ℝ) :
    ∑ x : α × β, (p x.1 * q x.2) * (f x.1 * g x.2) = (∑ a, p a * f a) * ∑ b, q b * g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- One-coordinate marginal of a product law. -/
theorem sum_prod_marg {n : ℕ} {β : Type} [Fintype β] (π : Fin n → β → ℝ)
    (h1 : ∀ τ, ∑ x, π τ x = 1) (τ₀ : Fin n) (g : β → ℝ) :
    ∑ v : Fin n → β, (∏ τ, π τ (v τ)) * g (v τ₀) = ∑ x, π τ₀ x * g x := by
  classical
  let g' : ∀ _ : Fin n, β → ℝ := fun τ x => π τ x * (if τ = τ₀ then g x else 1)
  have hg : ∀ v : Fin n → β, ∏ τ, g' τ (v τ) = (∏ τ, π τ (v τ)) * g (v τ₀) := by
    intro v
    simp only [g']
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ τ₀ (fun τ => g (v τ)),
      if_pos (Finset.mem_univ _)]
  have hs : ∀ τ, ∑ x, g' τ x = if τ = τ₀ then ∑ x, π τ₀ x * g x else 1 := by
    intro τ
    simp only [g']
    by_cases hτ : τ = τ₀
    · subst hτ; simp
    · simp only [if_neg hτ, mul_one]; exact h1 τ
  rw [← Finset.sum_congr rfl fun v _ => hg v, ← Fintype.prod_sum]
  simp only [hs]
  rw [Finset.prod_ite_eq' Finset.univ τ₀ (fun _ => ∑ x, π τ₀ x * g x), if_pos (Finset.mem_univ _)]

theorem SchedInterval.len_le_H {t' H : ℕ} (a : SchedInterval t' H) : a.len ≤ H :=
  Nat.lt_succ_iff.1 a.data.1.1.isLt

/-- The probability of a hit of length `b ≥ 1` at a time is at most `q_b`. -/
theorem hit_prob_le {d H : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ} (τ₀ : Fin (t + 1)) (b : ℕ)
    (hb1 : 1 ≤ b) :
    ∑ v : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) *
      (if ((v τ₀ : Fin (H + 1)) : ℕ) = b then 1 else 0) ≤ qRev d κ c b := by
  rw [sum_prod_marg (fun τ x => revHitLaw d H κ c τ x) (fun τ => revHitLaw_sum H τ) τ₀
    (fun x => if (x : ℕ) = b then 1 else 0)]
  by_cases hb : b < H + 1
  · rw [Finset.sum_eq_single (⟨b, hb⟩ : Fin (H + 1))]
    · simp only [if_true, mul_one]
      exact revHitLaw_le_qRev hd hκ hc H τ₀ _ (by simpa using hb1)
    · intro x _ hx
      rw [if_neg (fun h => hx (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun x _ => by rw [if_neg (by have := x.isLt; omega), mul_zero]]
    exact (qRev_pos (by omega) hκ.1 hc.1 b).le

theorem revHit_prod_nonneg {d H : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ}
    (v : Fin (t + 1) → Fin (H + 1)) : 0 ≤ ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ) :=
  Finset.prod_nonneg fun τ _ => revHitLaw_nonneg hd hκ hc H τ (v τ)

theorem sum_revHit_prod {d H : ℕ} {κ c : ℚ} {t : ℕ} :
    ∑ v : Fin (t + 1) → Fin (H + 1), ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun τ _ => revHitLaw_sum H τ

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  {𝓜 : RDModel P Qd t H Qlen r₁ κ c B} {hd : 2 ≤ d} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
  {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- The torus value of the class-`S` increment. -/
theorem aeval_zS (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) (y : Fin 6 → ℂ) :
    MvPolynomial.aeval y (𝓜.zS ξ w ρ η h hits a) =
      if a.len = 1 then ((pm ξ 1 : ℝ) : ℂ)⁻¹ * MvPolynomial.aeval y (𝓜.Xa w ρ η h a)
      else if ((hits (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then
        ((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ)⁻¹ * MvPolynomial.aeval y (𝓜.Xa w ρ η h a)
      else 0 := by
  unfold RDModel.zS
  split_ifs <;> simp [map_mul]

/-- The mean of `X_a` under the slot-conditional pair law: only the `O` part survives (PCENT). -/
theorem mean_Xa_eq (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) (y : Fin 6 → ℂ) :
    ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
      MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a) =
    ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
      XO 𝓜 (wt σ u) (rh u) η h a y := by
  have hP : ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
      XP 𝓜 (wt σ u) (rh u) η h a y = 0 := by
    unfold XP
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun nm hnm => ?_
    obtain ⟨hnm1, hk⟩ := Finset.mem_filter.1 hnm
    have hn := (mem_namesOf 𝓜).1 hnm1
    have hkP : 𝓜.nKind nm = NKind.P := (kind_of_S hH ha hn).resolve_left hk
    have e : ∀ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
        (𝓜.fore (wt σ u) nm * MvPolynomial.aeval y (𝓜.coef (wt σ u) (rh u) η nm) *
          (1 + 𝓜.ξof h nm)) =
        (𝓜.fore (repW σ) nm * (1 + 𝓜.ξof h nm)) * (((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
          MvPolynomial.aeval y (𝓜.coef (wt σ u) (rh u) η nm)) := by
      intro u
      rw [fore_wt hH σ u η nm]
      ring
    rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum,
      mean_coef_P_zero hH hn hkP σ η y, mul_zero]
  simp_rw [aeval_Xa_split hH ha, mul_add]
  rw [Finset.sum_add_distrib, hP, add_zero]


/-- The law of the bare readout experiment at the slot path `σ`: the (letter, priority) pairs
(`piS`, P1) and the reverse-trial hit lengths (`revHitLaw`, T2), independent. -/
noncomputable def piO (Qd : Quadrature d m) (σ : Fin t → Fin d) (H : ℕ) (κ c : ℚ)
    (x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1))) : ℝ :=
  (∏ j, piS Qd σ j (x.1 j)) * ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (x.2 τ)

/-- The torus value of the class-`S` increment on the projected word. -/
noncomputable def Zv (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (σ : Fin t → Fin d)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (a : SchedInterval (t + 1) H)
    (x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1))) : ℂ :=
  MvPolynomial.aeval y (𝓜.zS ξ (wt σ x.1) (rh x.1) η h x.2 a)

theorem piO_nonneg (hd2 : 2 ≤ d) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (σ : Fin t → Fin d)
    (x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1))) : 0 ≤ piO Qd σ H κ c x :=
  mul_nonneg (prod_piS_nonneg Qd σ x.1) (revHit_prod_nonneg hd2 hκ hc x.2)

theorem piO_sum (hd2 : 2 ≤ d) (σ : Fin t → Fin d) :
    ∑ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)), piO Qd σ H κ c x = 1 := by
  have := sum_prod_mul_R (fun u : Fin t → Letter d × Fin m => ∏ j, piS Qd σ j (u j))
    (fun v : Fin (t + 1) → Fin (H + 1) => ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ))
    (fun _ => 1)
    (fun _ => 1)
  simp only [mul_one] at this
  unfold piO
  rw [this, sum_prod_piS (by omega) Qd σ, sum_revHit_prod, one_mul]

theorem sum_piO_mul (σ : Fin t → Fin d) (f : (Fin t → Letter d × Fin m) → ℂ)
    (g : (Fin (t + 1) → Fin (H + 1)) → ℂ) :
    ∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * (f x.1 * g x.2) =
      (∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) * f u) *
        ∑ v : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ) : ℝ) : ℂ) * g v := by
  unfold piO
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- `‖X_a(y)‖ ≤ p_m · M` uniformly on the projected word (from (R18), (R20)). -/
theorem norm_Xa_wt_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) {C₂₀ ϑ : ℝ}
    (hR : r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len))
    (u : Fin t → Letter d × Fin m) :
    ‖MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a)‖ ≤
      pm ξ a.len * (2 * (𝓜.Wenv (repW σ) a.start a.len + 𝓜.Wenv (repW σ) a.start a.len ^ 2) *
        (C₂₀ * t₀ * ϑ ^ a.len)) := by
  have h1 := norm_aeval_Xa_le hH ha (wt σ u) (rh u) η h ht₀ hy hrz
  rw [Wenv_wt hH σ u η] at h1
  have hW0 : 0 ≤ 𝓜.Wenv (repW σ) a.start a.len := (hH.envBd _ _ _).1
  refine h1.trans ?_
  calc 2 * (𝓜.Wenv (repW σ) a.start a.len + 𝓜.Wenv (repW σ) a.start a.len ^ 2) *
        r20S 𝓜 K ε t₀ a
      ≤ 2 * (𝓜.Wenv (repW σ) a.start a.len + 𝓜.Wenv (repW σ) a.start a.len ^ 2) *
        (pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len)) := by gcongr
    _ = _ := by ring

theorem pm_pos {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < 1) (m' : ℕ) (hm : 1 ≤ m') : 0 < pm ξ m' := by
  unfold pm
  have h1 : 0 < 1 - ξ := by linarith
  have h2 : (0 : ℝ) < 2 * m' := by have : (1 : ℝ) ≤ m' := by exact_mod_cast hm
                                   linarith
  exact div_pos (mul_pos (pow_pos hξ.1 2) (pow_pos h1 _)) h2

/-- **(R21), linear term**: `‖E z_a‖ ≤ 2 C₂₀ t₀ ϑ^m W²` (the `P` part has mean zero, the trial
division cancels against the hit probability, the `O` part carries `W²`). -/
theorem mean_Z_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hξ : 0 < ξ ∧ ξ < 1)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) {C₂₀ ϑ : ℝ}
    (hR : r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len)) :
    ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x‖ ≤
      2 * (C₂₀ * t₀ * ϑ ^ a.len) * 𝓜.Wenv (repW σ) a.start a.len ^ 2 := by
  set W := 𝓜.Wenv (repW σ) a.start a.len with hW
  have hpm := pm_pos hξ a.len a.len_pos
  -- the mean of `X_a` and its bound `2 W² r20S`
  set EX : ℂ := ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
    MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a) with hEX
  have hEXb : ‖EX‖ ≤ 2 * W ^ 2 * r20S 𝓜 K ε t₀ a := by
    rw [hEX, mean_Xa_eq hH ha σ η h y]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u : Fin t → Letter d × Fin m,
          ‖((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) * XO 𝓜 (wt σ u) (rh u) η h a y‖
        ≤ ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
            (2 * W ^ 2 * r20S 𝓜 K ε t₀ a) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (prod_piS_nonneg Qd σ u)]
          have := norm_XO_le hH ha (wt σ u) (rh u) η h ht₀ hy hrz
          rw [Wenv_wt hH σ u η] at this
          exact mul_le_mul_of_nonneg_left this (prod_piS_nonneg Qd σ u)
      _ = 2 * W ^ 2 * r20S 𝓜 K ε t₀ a := by
          rw [← Finset.sum_mul, sum_prod_piS (by omega) Qd σ, one_mul]
  have hB : ‖EX‖ ≤ pm ξ a.len * (2 * (C₂₀ * t₀ * ϑ ^ a.len) * W ^ 2) := by
    refine hEXb.trans ?_
    calc 2 * W ^ 2 * r20S 𝓜 K ε t₀ a ≤ 2 * W ^ 2 * (pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len)) := by
          gcongr
      _ = _ := by ring
  have hBnn : 0 ≤ pm ξ a.len * (2 * (C₂₀ * t₀ * ϑ ^ a.len) * W ^ 2) := (norm_nonneg _).trans hB
  by_cases hlen : a.len = 1
  · have hZ : ∀ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)),
        ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x =
        ((piO Qd σ H κ c x : ℝ) : ℂ) *
          ((((pm ξ 1 : ℝ) : ℂ)⁻¹ * MvPolynomial.aeval y (𝓜.Xa (wt σ x.1) (rh x.1) η h a)) * 1) := by
      intro x
      unfold Zv
      rw [aeval_zS, if_pos hlen, mul_one]
    have hS := sum_piO_mul (Qd := Qd) (H := H) (κ := κ) (c := c) σ
      (fun u => ((pm ξ 1 : ℝ) : ℂ)⁻¹ * MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a))
      (fun _ => (1 : ℂ))
    beta_reduce at hS
    have hfac : ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
        (((pm ξ 1 : ℝ) : ℂ)⁻¹ * MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a)) =
        ((pm ξ 1 : ℝ) : ℂ)⁻¹ * EX := by
      rw [hEX, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hone : ∑ v : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ) : ℝ) : ℂ) * 1 = 1 := by
      simp only [mul_one]
      rw [← Complex.ofReal_sum, sum_revHit_prod, Complex.ofReal_one]
    have hpm1 : pm ξ 1 = pm ξ a.len := by rw [hlen]
    rw [Finset.sum_congr rfl fun x _ => hZ x, hS, hfac, hone, mul_one, norm_mul, norm_inv,
      Complex.norm_real, hpm1, Real.norm_of_nonneg hpm.le, inv_mul_le_iff₀ hpm]
    exact hB
  · have hm2 : 1 ≤ a.len - 1 := by have := a.len_pos; omega
    have hq := qRev_pos (by omega : 1 ≤ d) hκ.1 hc.1 (a.len - 1)
    have hZ : ∀ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)),
        ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x =
        ((piO Qd σ H κ c x : ℝ) : ℂ) *
          ((((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ)⁻¹ *
            MvPolynomial.aeval y (𝓜.Xa (wt σ x.1) (rh x.1) η h a)) *
            (if ((x.2 (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0)) := by
      intro x
      unfold Zv
      rw [aeval_zS, if_neg hlen]
      split_ifs <;> simp
    have hS := sum_piO_mul (Qd := Qd) (H := H) (κ := κ) (c := c) σ
      (fun u => ((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ)⁻¹ *
        MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a))
      (fun v => if ((v (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then (1 : ℂ) else 0)
    beta_reduce at hS
    have hfac : ∑ u : Fin t → Letter d × Fin m, ((∏ j, piS Qd σ j (u j) : ℝ) : ℂ) *
        (((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ)⁻¹ *
          MvPolynomial.aeval y (𝓜.Xa (wt σ u) (rh u) η h a)) =
        ((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ)⁻¹ * EX := by
      rw [hEX, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl fun x _ => hZ x, hS, hfac]
    set Ph : ℝ := ∑ v : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) *
      (if ((v (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0) with hPh
    have hPhC : ∑ v : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ) : ℝ) : ℂ) *
        (if ((v (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then (1 : ℂ) else 0) = (Ph : ℂ) := by
      rw [hPh, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hPhC]
    have hPh0 : 0 ≤ Ph := Finset.sum_nonneg fun v _ => mul_nonneg
      (revHit_prod_nonneg (by omega) hκ hc v) (by split_ifs <;> norm_num)
    have hPh1 : Ph ≤ qRev d κ c (a.len - 1) := hit_prob_le (by omega) hκ hc (procTime a) _ hm2
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos hpm hq).le, Real.norm_of_nonneg hPh0]
    calc (pm ξ a.len * qRev d κ c (a.len - 1))⁻¹ * ‖EX‖ * Ph
        ≤ (pm ξ a.len * qRev d κ c (a.len - 1))⁻¹ *
            (pm ξ a.len * (2 * (C₂₀ * t₀ * ϑ ^ a.len) * W ^ 2)) * qRev d κ c (a.len - 1) := by
          gcongr
      _ = 2 * (C₂₀ * t₀ * ϑ ^ a.len) * W ^ 2 := by
          field_simp


theorem sum_piO_mul_R (σ : Fin t → Fin d) (f : (Fin t → Letter d × Fin m) → ℝ)
    (g : (Fin (t + 1) → Fin (H + 1)) → ℝ) :
    ∑ x, piO Qd σ H κ c x * (f x.1 * g x.2) =
      (∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) * f u) *
        ∑ v : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) * g v := by
  unfold piO
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **(R21), moments**: `E‖z_a‖^s ≤ M^s` (`m = 1`) resp. `≤ q_{m−1} (q_{m−1}^{-1} M)^s` (`m ≥ 2`, the
hit probability times the trial division to the power `s`), with `M = 2(W + W²) C₂₀ t₀ ϑ^m`. -/
theorem moment_Z_le (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hξ : 0 < ξ ∧ ξ < 1)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) {C₂₀ ϑ : ℝ}
    (hC₂₀ : 0 ≤ C₂₀) (hϑ0 : 0 ≤ ϑ)
    (hR : r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len)) {e : ℝ} (he : 0 < e) :
    ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ e ≤
      if a.len = 1 then
        (2 * (𝓜.Wenv (repW σ) a.start a.len + 𝓜.Wenv (repW σ) a.start a.len ^ 2) *
          (C₂₀ * t₀ * ϑ ^ a.len)) ^ e
      else qRev d κ c (a.len - 1) * ((qRev d κ c (a.len - 1))⁻¹ *
        (2 * (𝓜.Wenv (repW σ) a.start a.len + 𝓜.Wenv (repW σ) a.start a.len ^ 2) *
          (C₂₀ * t₀ * ϑ ^ a.len))) ^ e := by
  set W := 𝓜.Wenv (repW σ) a.start a.len with hW
  have hW0 : 0 ≤ W := (hH.envBd _ _ _).1
  set M := 2 * (W + W ^ 2) * (C₂₀ * t₀ * ϑ ^ a.len) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpm := pm_pos hξ a.len a.len_pos
  have hX := norm_Xa_wt_le hH ha σ η h ht₀ hy hrz hR
  have hd2 : 2 ≤ d := hd
  by_cases hlen : a.len = 1
  · rw [if_pos hlen]
    have hZ : ∀ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)),
        ‖Zv 𝓜 ξ σ η h y a x‖ ≤ M := by
      intro x
      unfold Zv
      rw [aeval_zS, if_pos hlen, norm_mul, norm_inv, Complex.norm_real,
        show pm ξ 1 = pm ξ a.len by rw [hlen], Real.norm_of_nonneg hpm.le, inv_mul_le_iff₀ hpm]
      exact hX x.1
    calc ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ e
        ≤ ∑ x, piO Qd σ H κ c x * M ^ e := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hZ x) he.le)
            (piO_nonneg hd2 hκ hc σ x)
      _ = M ^ e := by rw [← Finset.sum_mul, piO_sum hd2 σ, one_mul]
  · rw [if_neg hlen]
    have hm2 : 1 ≤ a.len - 1 := by have := a.len_pos; omega
    set q := qRev d κ c (a.len - 1) with hqdef
    have hq := qRev_pos (by omega : 1 ≤ d) hκ.1 hc.1 (a.len - 1)
    have hZ : ∀ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)),
        ‖Zv 𝓜 ξ σ η h y a x‖ ^ e ≤ (q⁻¹ * M) ^ e *
          (1 * if ((x.2 (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0) := by
      intro x
      unfold Zv
      rw [aeval_zS, if_neg hlen, one_mul]
      split_ifs with hhit
      · rw [mul_one]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ he.le
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hpm hq).le,
          mul_inv_rev, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((inv_mul_le_iff₀ hpm).2 (hX x.1)) (inv_nonneg.2 hq.le)
      · rw [norm_zero, Real.zero_rpow he.ne', mul_zero]
    calc ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ e
        ≤ ∑ x, piO Qd σ H κ c x * ((q⁻¹ * M) ^ e *
            (1 * if ((x.2 (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0)) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hZ x) (piO_nonneg hd2 hκ hc σ x)
      _ = (q⁻¹ * M) ^ e * ∑ x, piO Qd σ H κ c x *
            (1 * if ((x.2 (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (q⁻¹ * M) ^ e * q := by
          have hS := sum_piO_mul_R (Qd := Qd) (H := H) (κ := κ) (c := c) σ (fun _ => (1 : ℝ))
            (fun v => if ((v (procTime a) : Fin (H + 1)) : ℕ) = a.len - 1 then 1 else 0)
          beta_reduce at hS
          rw [hS]
          simp only [mul_one]
          rw [sum_prod_piS (by omega) Qd σ, one_mul]
          exact mul_le_mul_of_nonneg_left (hit_prob_le hd2 hκ hc (procTime a) _ hm2)
            (by positivity)
      _ = q * (q⁻¹ * M) ^ e := mul_comm _ _

theorem rpow_W_le {W Wm e : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ Wm) (he : 2 ≤ e) :
    W ^ e ≤ Wm ^ (e - 2) * W ^ 2 := by
  have h2 : W ^ e = W ^ (e - 2) * W ^ (2 : ℝ) := by
    rw [← Real.rpow_add' h0 (by linarith)]
    congr 1
    ring
  rw [h2, Real.rpow_two]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 h1 (by linarith)) (sq_nonneg W)

theorem rpow_le_self_of_le_one {x e : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (he : 1 ≤ e) : x ^ e ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_ge h0 h1 he
  rwa [Real.rpow_one] at this

/-- **The numerical part of (R21)**: with `ρ_e = ϑ^e (d/κ)^{e−1} < 1` (`hκϑ`) the trial division
to the power `e` is compensated by the geometric decay, `≤ K_e t₀ e^{−b₀ m} W²`. -/
theorem num_bound {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1) (hc0 : 0 < c)
    {e ϑ b₀ A₀ Wm : ℝ} (he : 2 ≤ e) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hA₀ : 0 ≤ A₀) (hWm : 0 ≤ Wm)
    (hbϑ : ϑ ≤ Real.exp (-b₀)) (hbρ : ϑ ^ e * ((d : ℝ) / κ) ^ (e - 1) ≤ Real.exp (-b₀))
    {mm : ℕ} (hmm : 1 ≤ mm) {W t₀ M : ℝ} (hW0 : 0 ≤ W) (hWW : W ≤ Wm) (ht₀ : 0 < t₀)
    (ht₀1 : t₀ ≤ 1) (hM0 : 0 ≤ M) (hM : M ≤ A₀ * W * t₀ * ϑ ^ mm) :
    (if mm = 1 then M ^ e else qRev d κ c (mm - 1) * ((qRev d κ c (mm - 1))⁻¹ * M) ^ e) ≤
      (A₀ ^ e * Wm ^ (e - 2) + (c : ℝ) * (A₀ * ϑ / c) ^ e * Wm ^ (e - 2) /
        (ϑ ^ e * ((d : ℝ) / κ) ^ (e - 1))) * (t₀ * Real.exp (-(b₀ * mm)) * W ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hκ0 : (0 : ℝ) < κ := Rat.cast_pos.2 hκ.1
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc0
  set D : ℝ := (d : ℝ) / κ with hD
  have hD0 : 0 < D := div_pos hd' hκ0
  set ρ := ϑ ^ e * D ^ (e - 1) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hWs := rpow_W_le hW0 hWW he
  have hts := rpow_le_self_of_le_one ht₀ ht₀1 (by linarith : (1 : ℝ) ≤ e)
  have hK1 : 0 ≤ A₀ ^ e * Wm ^ (e - 2) := by positivity
  have hK2 : 0 ≤ (c : ℝ) * (A₀ * ϑ / c) ^ e * Wm ^ (e - 2) / ρ := by positivity
  have hbase : 0 ≤ t₀ * Real.exp (-(b₀ * mm)) * W ^ 2 := by positivity
  split_ifs with h1
  · subst h1
    have hϑs := rpow_le_self_of_le_one hϑ0 hϑ1.le (by linarith : (1 : ℝ) ≤ e)
    have hϑb : ϑ ^ e ≤ Real.exp (-(b₀ * ((1 : ℕ) : ℝ))) := by
      rw [Nat.cast_one, mul_one]; exact hϑs.trans hbϑ
    calc M ^ e ≤ (A₀ * W * t₀ * ϑ ^ 1) ^ e := Real.rpow_le_rpow hM0 hM (by linarith)
      _ = A₀ ^ e * W ^ e * t₀ ^ e * ϑ ^ e := by
          rw [pow_one, Real.mul_rpow (by positivity) hϑ0.le, Real.mul_rpow (by positivity) ht₀.le,
            Real.mul_rpow hA₀ hW0]
      _ ≤ A₀ ^ e * (Wm ^ (e - 2) * W ^ 2) * t₀ * Real.exp (-(b₀ * ((1 : ℕ) : ℝ))) := by
          gcongr
      _ = (A₀ ^ e * Wm ^ (e - 2)) * (t₀ * Real.exp (-(b₀ * ((1 : ℕ) : ℝ))) * W ^ 2) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hbase
          linarith
  · have hn : mm = (mm - 1) + 1 := by omega
    set k := mm - 1 with hk
    have hq : qRev d κ c k = (c : ℝ) / D ^ k := by
      unfold qRev
      rw [hD, div_pow]
      field_simp
    have hq0 : 0 < qRev d κ c k := by rw [hq]; positivity
    have hX : (qRev d κ c k)⁻¹ * M ≤ (A₀ * W * t₀ * ϑ / c) * (D * ϑ) ^ k := by
      rw [hq, inv_div]
      calc D ^ k / c * M ≤ D ^ k / c * (A₀ * W * t₀ * ϑ ^ mm) := by gcongr
        _ = _ := by
            rw [hn, pow_succ, mul_pow]
            field_simp
    have hX0 : 0 ≤ (qRev d κ c k)⁻¹ * M := by positivity
    have hpow : ((D * ϑ) ^ k) ^ e = (D ^ e * ϑ ^ e) ^ k := by
      rw [← Real.rpow_natCast (D * ϑ) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) e,
        Real.rpow_mul (by positivity), Real.rpow_natCast, Real.mul_rpow hD0.le hϑ0.le]
    have hρD : D ^ e * ϑ ^ e = ρ * D := by
      rw [hρdef, Real.rpow_sub_one hD0.ne']
      field_simp
    have hsplit : (A₀ * W * t₀ * ϑ / c) ^ e = (A₀ * ϑ / c) ^ e * W ^ e * t₀ ^ e := by
      rw [show A₀ * W * t₀ * ϑ / c = (A₀ * ϑ / c) * W * t₀ by ring,
        Real.mul_rpow (by positivity) ht₀.le, Real.mul_rpow (by positivity) hW0]
    have hρk : ρ ^ k ≤ ρ⁻¹ * Real.exp (-(b₀ * mm)) := by
      have h1' : ρ ^ mm ≤ Real.exp (-b₀) ^ mm := pow_le_pow_left₀ hρ0.le hbρ mm
      rw [← Real.exp_nat_mul] at h1'
      rw [show (mm : ℝ) * -b₀ = -(b₀ * mm) by ring] at h1'
      have h2 : ρ ^ mm = ρ ^ k * ρ := by rw [hn, pow_succ]
      rw [h2] at h1'
      rw [le_inv_mul_iff₀ hρ0, mul_comm]
      exact h1'
    calc qRev d κ c k * ((qRev d κ c k)⁻¹ * M) ^ e
        ≤ qRev d κ c k * ((A₀ * W * t₀ * ϑ / c) * (D * ϑ) ^ k) ^ e := by gcongr
      _ = c * (A₀ * W * t₀ * ϑ / c) ^ e * ρ ^ k := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow, hρD, mul_pow, hq]
          field_simp
      _ ≤ c * ((A₀ * ϑ / c) ^ e * (Wm ^ (e - 2) * W ^ 2) * t₀) *
            (ρ⁻¹ * Real.exp (-(b₀ * mm))) := by
          rw [hsplit]
          gcongr
      _ = (c : ℝ) * (A₀ * ϑ / c) ^ e * Wm ^ (e - 2) / ρ *
            (t₀ * Real.exp (-(b₀ * mm)) * W ^ 2) := by
          field_simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hbase
          linarith

end Experiment

/-! ## 9. (R21) per interval, the sum over the retained intervals -/

section R21

/-- The constant `K_e` of the numerical part of (R21). -/
noncomputable def Kc (d : ℕ) (κ c : ℚ) (A₀ Wm ϑ e : ℝ) : ℝ :=
  A₀ ^ e * Wm ^ (e - 2) + (c : ℝ) * (A₀ * ϑ / c) ^ e * Wm ^ (e - 2) /
    (ϑ ^ e * ((d : ℝ) / κ) ^ (e - 1))

theorem Kc_nonneg {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1) (hc0 : 0 < c)
    {A₀ Wm ϑ : ℝ} (hA₀ : 0 ≤ A₀) (hWm : 0 ≤ Wm) (hϑ0 : 0 < ϑ) (e : ℝ) :
    0 ≤ Kc d κ c A₀ Wm ϑ e := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hκ0 : (0 : ℝ) < κ := Rat.cast_pos.2 hκ.1
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc0
  have hD : (0 : ℝ) < (d : ℝ) / κ := div_pos hd' hκ0
  unfold Kc
  have h1 : 0 ≤ A₀ ^ e := Real.rpow_nonneg hA₀ e
  have h2 : 0 ≤ Wm ^ (e - 2) := Real.rpow_nonneg hWm _
  have h3 : 0 ≤ (A₀ * ϑ / c) ^ e := Real.rpow_nonneg (by positivity) e
  have h4 : 0 < ϑ ^ e * ((d : ℝ) / κ) ^ (e - 1) :=
    mul_pos (Real.rpow_pos_of_pos hϑ0 e) (Real.rpow_pos_of_pos hD _)
  positivity

theorem procTime_mem_times {t H : ℕ} (a : SchedInterval (t + 1) H) :
    ((procTime a : Fin (t + 1)) : ℕ) ∈ a.times := by
  have h3 : a.off < a.len := a.data.2.2
  have h4 : 1 ≤ a.len := a.len_pos
  unfold procTime SchedInterval.times
  simp only [Finset.mem_Ico]
  split_ifs <;> omega

theorem retained_disjoint {t' H : ℕ} {sch : Fin t' → Draw H} {a b : SchedInterval t' H}
    (ha : a ∈ retained sch) (hb : b ∈ retained sch) (hab : a ≠ b) : Disjoint a.times b.times :=
  (admissibleDisjoint_of_subset_retained (Finset.Subset.refl _)).2 ha hb hab

theorem start_mem_times {t' H : ℕ} (a : SchedInterval t' H) : (a.start : ℕ) ∈ a.times := by
  have := a.len_pos
  unfold SchedInterval.times
  simp only [Finset.mem_Ico]
  omega

/-- The sum over the retained intervals of a function of `(start, length)` is at most the sum over
all `(s', m')` (retained intervals have distinct starts). -/
theorem sum_retained_le {t H : ℕ} (sch : Fin (t + 1) → Draw H)
    (S : Finset (SchedInterval (t + 1) H)) (hS : S ⊆ retained sch) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    ∑ a ∈ S, f a.start a.len ≤
      ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1), f s' m' := by
  classical
  have hinj : Set.InjOn (fun a : SchedInterval (t + 1) H => ((a.start : ℕ), a.len)) S := by
    intro a ha b hb hab
    by_contra hne
    simp only [Prod.mk.injEq] at hab
    have hd := retained_disjoint (hS ha) (hS hb) hne
    have h1 := start_mem_times a
    have h2 := start_mem_times b
    rw [← hab.1] at h2
    exact Finset.disjoint_left.1 hd h1 h2
  rw [← Finset.sum_product' (f := fun i j => f i j)]
  calc ∑ a ∈ S, f a.start a.len
      = ∑ x ∈ S.image (fun a : SchedInterval (t + 1) H => ((a.start : ℕ), a.len)), f x.1 x.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ Finset.range (t + 1) ×ˢ Finset.Icc 1 (t + 1), f x.1 x.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf _ _)
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
        have h1 := a.len_pos
        have h2 := a.fits
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        refine ⟨a.start.isLt, h1, ?_⟩
        omega

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  {𝓜 : RDModel P Qd t H Qlen r₁ κ c B} {hd : 2 ≤ d} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
  {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **(R21)** at one retained class-`S` interval: the exponent of POWPROD is at most
`C_R t₀ e^{−b₀ m} W²`. -/
theorem block_bound (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hξ : 0 < ξ ∧ ξ < 1)
    {a : SchedInterval (t + 1) H} (ha : a.cls = false) (σ : Fin t → Fin d) (η : 𝓜.ΦHid)
    (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) {y : Fin 6 → ℂ}
    (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B)) (hrz : K.rz B ≤ 1) (hWm : 0 ≤ K.Wmax)
    {C₂₀ ϑ b₀ Cp p₀ : ℝ} (hC₂₀ : 0 ≤ C₂₀) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hp₀ : 2 ≤ p₀)
    (hCp : 0 ≤ Cp) (hbϑ : ϑ ≤ Real.exp (-b₀))
    (hb2 : ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1) ≤ Real.exp (-b₀))
    (hbp : ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1) ≤ Real.exp (-b₀))
    (hR : r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len)) :
    p₀ * ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x‖ +
      Cp * ∑ x, piO Qd σ H κ c x * (‖Zv 𝓜 ξ σ η h y a x‖ ^ (2 : ℝ) +
        ‖Zv 𝓜 ξ σ η h y a x‖ ^ p₀) ≤
    (p₀ * (2 * C₂₀) + Cp * (Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ 2 +
        Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ p₀)) *
      (t₀ * Real.exp (-(b₀ * a.len)) * 𝓜.Wenv (repW σ) a.start a.len ^ 2) := by
  set W := 𝓜.Wenv (repW σ) a.start a.len with hW
  have hW0 : 0 ≤ W := (hH.envBd _ _ _).1
  have hW1 : W ≤ K.Wmax := (hH.envBd _ _ _).2
  have hm1 := a.len_pos
  set A₀ := 2 * (1 + K.Wmax) * C₂₀ with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set M := 2 * (W + W ^ 2) * (C₂₀ * t₀ * ϑ ^ a.len) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMle : M ≤ A₀ * W * t₀ * ϑ ^ a.len := by
    have : W + W ^ 2 ≤ (1 + K.Wmax) * W := by nlinarith
    calc M = 2 * (W + W ^ 2) * (C₂₀ * t₀ * ϑ ^ a.len) := rfl
      _ ≤ 2 * ((1 + K.Wmax) * W) * (C₂₀ * t₀ * ϑ ^ a.len) := by gcongr
      _ = A₀ * W * t₀ * ϑ ^ a.len := by rw [hA₀]; ring
  have hϑm : ϑ ^ a.len ≤ Real.exp (-(b₀ * a.len)) := by
    calc ϑ ^ a.len ≤ Real.exp (-b₀) ^ a.len := pow_le_pow_left₀ hϑ0.le hbϑ _
      _ = Real.exp (-(b₀ * a.len)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hbase : 0 ≤ t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2 := by positivity
  -- linear term
  have hlin : ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x‖ ≤
      2 * C₂₀ * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2) := by
    refine (mean_Z_le hH hκ hc hξ ha σ η h ht₀.le hy hrz hR).trans ?_
    calc 2 * (C₂₀ * t₀ * ϑ ^ a.len) * W ^ 2 = 2 * C₂₀ * (t₀ * ϑ ^ a.len * W ^ 2) := by ring
      _ ≤ 2 * C₂₀ * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2) := by gcongr
  -- the two moments
  have hmom : ∀ e : ℝ, 2 ≤ e → ϑ ^ e * ((d : ℝ) / κ) ^ (e - 1) ≤ Real.exp (-b₀) →
      ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ e ≤
        Kc d κ c A₀ K.Wmax ϑ e * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2) := by
    intro e he hbe
    refine (moment_Z_le hH hκ hc hξ ha σ η h ht₀.le hy hrz hC₂₀ hϑ0.le hR (by linarith)).trans ?_
    exact num_bound hd hκ hc.1 he hϑ0 hϑ1 hA₀0 hWm hbϑ hbe hm1 hW0 hW1 ht₀ ht₀1 hM0 hMle
  have h2 := hmom 2 le_rfl hb2
  have hp := hmom p₀ hp₀ hbp
  have hsplit : ∑ x, piO Qd σ H κ c x * (‖Zv 𝓜 ξ σ η h y a x‖ ^ (2 : ℝ) +
      ‖Zv 𝓜 ξ σ η h y a x‖ ^ p₀) =
      ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ (2 : ℝ) +
        ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ p₀ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  have hp0 : 0 ≤ p₀ := by linarith
  calc p₀ * ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a x‖ +
        Cp * (∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ (2 : ℝ) +
          ∑ x, piO Qd σ H κ c x * ‖Zv 𝓜 ξ σ η h y a x‖ ^ p₀)
      ≤ p₀ * (2 * C₂₀ * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2)) +
        Cp * (Kc d κ c A₀ K.Wmax ϑ 2 * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2) +
          Kc d κ c A₀ K.Wmax ϑ p₀ * (t₀ * Real.exp (-(b₀ * a.len)) * W ^ 2)) := by
        gcongr
    _ = _ := by ring

end R21

/-! ## 10. The fibre bound: BLOCKS, POWPROD and (R21) at a fixed slot path -/

section FibreBound

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  {𝓜 : RDModel P Qd t H Qlen r₁ κ c B} {hd : 2 ≤ d} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
  {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **The fibre bound** (`readout.md:57–68`): conditional on the bare slot path `σ` and the
readout hidden data `h`, the `p₀`-moment of `S` over the in-interval (letter, priority) pairs and
the reverse-trial hits is at most `exp(c₁₉ ∑_{s,m} e^{−b₀ m} W_{s,m}²)`.  Increments on disjoint
retained intervals are independent (BLOCKS), each factor obeys POWPROD's one-step bound, and the
exponent is (R21) summed over the retained intervals. -/
theorem fibre_bound (H_epb : BlocksStmt) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ : 0 < ξ ∧ ξ < 1) (σ : Fin t → Fin d) (η : 𝓜.ΦHid) (h : 𝓜.Hd) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀1 : t₀ ≤ 1) {y : Fin 6 → ℂ} (hy : y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B))
    (hrz : K.rz B ≤ 1) (hWm : 0 ≤ K.Wmax) {C₂₀ ϑ b₀ Cp p₀ c19 : ℝ} (hC₂₀ : 0 ≤ C₂₀)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hp₀ : 2 ≤ p₀) (hCp : 0 ≤ Cp) (hbϑ : ϑ ≤ Real.exp (-b₀))
    (hb2 : ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1) ≤ Real.exp (-b₀))
    (hbp : ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1) ≤ Real.exp (-b₀))
    (hR : ∀ a : SchedInterval (t + 1) H, a.cls = false →
      r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len))
    (hPow : ∀ {Ω : Type} [Fintype Ω] (π : Ω → ℝ), (∀ ω, 0 ≤ π ω) → ∑ ω, π ω = 1 →
      ∀ Z : Ω → ℂ, ∑ ω, π ω * ‖1 + Z ω‖ ^ p₀ ≤
        Real.exp (p₀ * ‖∑ ω, (π ω : ℂ) * Z ω‖ + Cp * ∑ ω, π ω * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p₀)))
    (hc19 : (p₀ * (2 * C₂₀) + Cp * (Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ 2 +
        Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ p₀)) * t₀ ≤ c19) :
    ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
      ∑ v : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) *
        ‖MvPolynomial.aeval y (𝓜.Sb ξ (fun j => (u j).1) (rh u) η h v)‖ ^ p₀ ≤
      Real.exp (c19 * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
        Real.exp (-(b₀ * m')) * 𝓜.Wenv (repW σ) s' m' ^ 2) := by
  classical
  have hd2 : 2 ≤ d := hd
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = p₀ * (2 * C₂₀) + Cp *
      (Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ 2 +
        Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ p₀) := ⟨_, rfl⟩
  rw [← hCR] at hc19
  have hCR0 : 0 ≤ CR := by
    have hK2 := Kc_nonneg hd2 hκ hc.1 (A₀ := 2 * (1 + K.Wmax) * C₂₀) (by positivity) hWm hϑ0 2
    have hKp := Kc_nonneg hd2 hκ hc.1 (A₀ := 2 * (1 + K.Wmax) * C₂₀) (by positivity) hWm hϑ0 p₀
    rw [hCR]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hCp (add_nonneg hK2 hKp))
  obtain ⟨sS, hsS⟩ : ∃ sS : Finset (SchedInterval (t + 1) H),
      sS = (retained h.1).filter (fun a => a.cls = false) := ⟨_, rfl⟩
  -- K1: pass to the product experiment on the projected word
  have hK1 : ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
      ∑ v : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) *
        ‖MvPolynomial.aeval y (𝓜.Sb ξ (fun j => (u j).1) (rh u) η h v)‖ ^ p₀ =
      ∑ x, piO Qd σ H κ c x * ∏ a ∈ sS, ‖1 + Zv 𝓜 ξ σ η h y a x‖ ^ p₀ := by
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (f := fun u v => (∏ j, piS Qd σ j (u j)) *
      ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (v τ)) *
        ‖MvPolynomial.aeval y (𝓜.Sb ξ (fun j => (u j).1) (rh u) η h v)‖ ^ p₀))]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : ∏ j, piS Qd σ j (x.1 j) = 0
    · unfold piO; rw [h0]; simp
    · rw [← wt_eq_of_ne Qd σ h0, hsS]
      unfold piO Zv RDModel.Sb
      rw [map_prod, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
      simp only [map_add, map_one]
      ring
  rw [hK1]
  have hcoe : ∀ x : (Fin t → Letter d × Fin m) × (Fin (t + 1) → Fin (H + 1)),
      ∏ a : sS, ‖1 + Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀ = ∏ a ∈ sS, ‖1 + Zv 𝓜 ξ σ η h y a x‖ ^ p₀ := by
    intro x
    have := Finset.prod_coe_sort sS (fun a => ‖1 + Zv 𝓜 ξ σ η h y a x‖ ^ p₀)
    beta_reduce at this
    exact this
  simp_rw [← hcoe]
  have hmem : ∀ a : sS, a.1 ∈ retained h.1 ∧ a.1.cls = false := fun a => by
    have h' : (a : SchedInterval (t + 1) H) ∈ (retained h.1).filter (fun a => a.cls = false) := by
      rw [← hsS]; exact a.2
    exact Finset.mem_filter.1 h'
  -- K3: BLOCKS
  have hblocks := expect_prod_two H_epb (piS Qd σ)
    (fun (τ : Fin (t + 1)) (b : Fin (H + 1)) => revHitLaw d H κ c τ b)
    (piS_sum (by omega) Qd σ) (fun τ => revHitLaw_sum H τ)
    (A := sS) (fun a => Sa a.1) (fun a => {procTime a.1})
    (by
      intro a b hab
      have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      have hdis := retained_disjoint (hmem a).1 (hmem b).1 hab'
      rw [Finset.disjoint_left]
      intro j hja hjb
      simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
      exact Finset.disjoint_left.1 hdis hja hjb)
    (by
      intro a b hab
      have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
      have hdis := retained_disjoint (hmem a).1 (hmem b).1 hab'
      rw [Finset.disjoint_singleton]
      intro he
      have h1 := procTime_mem_times a.1
      have h2 := procTime_mem_times b.1
      rw [he] at h1
      exact Finset.disjoint_left.1 hdis h1 h2)
    (fun a u v => ‖1 + Zv 𝓜 ξ σ η h y a.1 (u, v)‖ ^ p₀)
    (by
      intro a u v u' v' hu hv
      unfold Zv
      dsimp only
      rw [zS_wt_congr hH (hmem a).2 σ η h hu (hv _ (Finset.mem_singleton_self _))])
  have hblocks' : ∑ x, piO Qd σ H κ c x * ∏ a : sS, ‖1 + Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀ =
      ∏ a : sS, ∑ x, piO Qd σ H κ c x * ‖1 + Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀ := hblocks
  rw [hblocks']
  -- the sum over the retained intervals
  have hsum : ∑ a : sS, CR * (t₀ * Real.exp (-(b₀ * a.1.len)) *
      𝓜.Wenv (repW σ) a.1.start a.1.len ^ 2) ≤
      c19 * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
        Real.exp (-(b₀ * m')) * 𝓜.Wenv (repW σ) s' m' ^ 2 := by
    have e1 : ∑ a : sS, CR * (t₀ * Real.exp (-(b₀ * a.1.len)) *
        𝓜.Wenv (repW σ) a.1.start a.1.len ^ 2) =
        CR * t₀ * ∑ a ∈ sS, Real.exp (-(b₀ * a.len)) * 𝓜.Wenv (repW σ) a.start a.len ^ 2 := by
      have := Finset.sum_coe_sort sS (fun a => CR * (t₀ * Real.exp (-(b₀ * a.len)) *
        𝓜.Wenv (repW σ) a.start a.len ^ 2))
      beta_reduce at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsub : sS ⊆ retained h.1 := by rw [hsS]; exact Finset.filter_subset _ _
    have e2 := sum_retained_le h.1 sS hsub
      (fun i j => Real.exp (-(b₀ * j)) * 𝓜.Wenv (repW σ) i j ^ 2) (fun i j => by positivity)
    beta_reduce at e2
    have hS0 : 0 ≤ ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
        Real.exp (-(b₀ * m')) * 𝓜.Wenv (repW σ) s' m' ^ 2 := by positivity
    rw [e1]
    calc CR * t₀ * ∑ a ∈ sS, Real.exp (-(b₀ * a.len)) * 𝓜.Wenv (repW σ) a.start a.len ^ 2
        ≤ CR * t₀ * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
            Real.exp (-(b₀ * m')) * 𝓜.Wenv (repW σ) s' m' ^ 2 :=
          mul_le_mul_of_nonneg_left e2 (mul_nonneg hCR0 ht₀.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc19 hS0
  -- K4, K5: POWPROD's one-step bound per block, then (R21)
  calc ∏ a : sS, ∑ x, piO Qd σ H κ c x * ‖1 + Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀
      ≤ ∏ a : sS, Real.exp (p₀ * ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a.1 x‖ +
          Cp * ∑ x, piO Qd σ H κ c x * (‖Zv 𝓜 ξ σ η h y a.1 x‖ ^ (2 : ℝ) +
            ‖Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀)) :=
        Finset.prod_le_prod₀
          (fun a _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (piO_nonneg hd2 hκ hc σ x) (Real.rpow_nonneg (norm_nonneg _) _))
          (fun a _ => hPow (piO Qd σ H κ c) (piO_nonneg hd2 hκ hc σ) (piO_sum hd2 σ) _)
    _ = Real.exp (∑ a : sS, (p₀ * ‖∑ x, ((piO Qd σ H κ c x : ℝ) : ℂ) * Zv 𝓜 ξ σ η h y a.1 x‖ +
          Cp * ∑ x, piO Qd σ H κ c x * (‖Zv 𝓜 ξ σ η h y a.1 x‖ ^ (2 : ℝ) +
            ‖Zv 𝓜 ξ σ η h y a.1 x‖ ^ p₀))) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (le_trans ?_ hsum)
        refine Finset.sum_le_sum fun a _ => ?_
        have hb := block_bound hH hκ hc hξ (hmem a).2 σ η h ht₀ ht₀1 hy hrz hWm hC₂₀ hϑ0 hϑ1 hp₀
          hCp hbϑ hb2 hbp (hR a.1 (hmem a).2)
        rw [← hCR] at hb
        exact hb

end FibreBound


end CritFPTAS.AH.N.RD8S

/-! ## 11. RD8 -/

namespace CritFPTAS.AH.N

open Finset RD8S

/-- **RD8** (`AHRDNodes.lean:207`, frozen v1; `proof/readout.md:41–68`), from the frozen statements
of its `may_assume` nodes (R20) `r20_sum` and BLOCKS `expect_prod_blocks` (the latter at `Type`),
taken verbatim as the hypotheses `H_r20_sum`, `H_expect_prod_blocks`. -/
theorem rd8_S
    (H_r20_sum : ∀ {d : ℕ} (_hd : 2 ≤ d) {θ ϑ : ℝ} (_hθ : 0 < θ) (_hϑ : max θ (1 / (d : ℝ)) < ϑ)
      (_hϑ1 : ϑ < 1),
      ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
        ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
          ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ → ∀ mm : ℕ, 1 ≤ mm →
            ∀ S : Finset (ℕ × ℕ × ℕ),
              (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
              (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
                ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤ C₂₀ * t₀ * ϑ ^ mm)
    (H_expect_prod_blocks : ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
      [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
      (_hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (_hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
      (G : A → (∀ i, X i) → ℝ) (_hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω'),
      ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
        ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω)
    {d : ℕ} (hd : 2 ≤ d) {ϑ p₀ : ℝ} {κ c : ℚ}
    (hϑ : max (thetaW d) (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1 / Real.sqrt d) (hp₀ : 2 < p₀)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hκϑ : ∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ b₀ ξ₀ : ℝ, 0 < b₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀S : ℝ, 0 < t₀S ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀S →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            K.C19 b₀ * (2 * (n : ℝ) + 2) ^ K.C19 b₀ * Real.exp (K.C19 b₀ * T) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hθ := thetaW_pos hd
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (d : ℝ))
    ((le_max_right _ _).trans hϑ.le)
  have hsq : 1 < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hϑlt1 : ϑ < 1 := hϑ1.trans ((div_lt_one (by linarith)).2 hsq)
  obtain ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, HR⟩ := H_r20_sum hd hθ hϑ hϑlt1
  obtain ⟨Cp, hCp, Hpow⟩ := expect_one_add_rpow_le.{0} p₀ hp₀.le
  refine ⟨ε₀, hε₀, fun K hK ε hε hεε₀ => ?_⟩
  obtain ⟨-, -, -, -, hWm, -, hrad, -, hCε, h19, -⟩ := hK
  -- the rate `b₀`
  have hκ0 : (0 : ℝ) < κ := Rat.cast_pos.2 hκ.1
  have hD : (0 : ℝ) < (d : ℝ) / κ := div_pos hd0 hκ0
  have hρ₂1 : ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1) < 1 := hκϑ 2 ⟨le_rfl, hp₀.le⟩
  have hρp1 : ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1) < 1 := hκϑ p₀ ⟨hp₀.le, le_rfl⟩
  have hρ₂0 : 0 < ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hϑ0 _) (Real.rpow_pos_of_pos hD _)
  have hρp0 : 0 < ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1) :=
    mul_pos (Real.rpow_pos_of_pos hϑ0 _) (Real.rpow_pos_of_pos hD _)
  set b₀ := min (-Real.log ϑ) (min (-Real.log (ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1)))
    (-Real.log (ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1)))) with hb₀def
  have hb₀ : 0 < b₀ := by
    have h1 := Real.log_neg hϑ0 hϑlt1
    have h2 := Real.log_neg hρ₂0 hρ₂1
    have h3 := Real.log_neg hρp0 hρp1
    rw [hb₀def]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hexp : ∀ x : ℝ, 0 < x → b₀ ≤ -Real.log x → x ≤ Real.exp (-b₀) := by
    intro x hx hb
    calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (-b₀) := Real.exp_le_exp.2 (by linarith)
  have hbϑ : ϑ ≤ Real.exp (-b₀) := hexp ϑ hϑ0 (min_le_left _ _)
  have hb2 : ϑ ^ (2 : ℝ) * ((d : ℝ) / κ) ^ ((2 : ℝ) - 1) ≤ Real.exp (-b₀) :=
    hexp _ hρ₂0 ((min_le_right _ _).trans (min_le_left _ _))
  have hbp : ϑ ^ p₀ * ((d : ℝ) / κ) ^ (p₀ - 1) ≤ Real.exp (-b₀) :=
    hexp _ hρp0 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b₀, ξ₀, hb₀, hξ₀, fun ξ hξ hξξ₀ => ?_⟩
  have hξ1 : ξ < 1 := lt_of_le_of_lt hξξ₀ hξ₀1
  obtain ⟨C₂₀, t₂₀, hC₂₀, ht₂₀, HR'⟩ := HR ε ξ K.Cε hε hεε₀ hξ hξξ₀ hCε K.Clen
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = p₀ * (2 * C₂₀) + Cp *
      (Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ 2 +
        Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ p₀) := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by
    have hK2 := Kc_nonneg hd hκ hc.1 (A₀ := 2 * (1 + K.Wmax) * C₂₀) (by positivity) hWm hϑ0 2
    have hKp := Kc_nonneg hd hκ hc.1 (A₀ := 2 * (1 + K.Wmax) * C₂₀) (by positivity) hWm hϑ0 p₀
    rw [hCR]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hCp (add_nonneg hK2 hKp))
  have hc19 := (h19 b₀ hb₀).1
  refine ⟨min t₂₀ (min 1 (K.c19 b₀ / (CR + 1))), lt_min ht₂₀ (lt_min one_pos (by positivity)),
    fun t₀ ht₀ ht₀S => ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ B 𝓜 Ccap hH η y hy
  have ht₀₂₀ : t₀ ≤ t₂₀ := ht₀S.trans (min_le_left _ _)
  have ht₀1 : t₀ ≤ 1 := ht₀S.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₀c : t₀ ≤ K.c19 b₀ / (CR + 1) := ht₀S.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCRt : (p₀ * (2 * C₂₀) + Cp * (Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ 2 +
      Kc d κ c (2 * (1 + K.Wmax) * C₂₀) K.Wmax ϑ p₀)) * t₀ ≤ K.c19 b₀ := by
    rw [← hCR]
    have h1 : (CR + 1) * t₀ ≤ K.c19 b₀ := by
      rw [le_div_iff₀ (by linarith)] at ht₀c
      linarith
    nlinarith
  have hrz : K.rz B ≤ 1 := (hrad B).2.2.1
  -- (R20) at every class-`S` interval (LENGTH)
  have hR : ∀ a : SchedInterval (t + 1) H, a.cls = false →
      r20S 𝓜 K ε t₀ a ≤ pm ξ a.len * (C₂₀ * t₀ * ϑ ^ a.len) := by
    intro a _
    have h20 := HR' t₀ ht₀ ht₀₂₀ a.len a.len_pos ((𝓜.namesOf a).image 𝓜.nShape) (by
      intro x hx
      obtain ⟨nm, hnm, rfl⟩ := Finset.mem_image.1 hx
      have hl := hH.length nm a ((mem_namesOf 𝓜).1 hnm)
      exact ⟨hl.1, hl.2.1, hl.2.2.1⟩)
    rw [div_le_iff₀ (pm_pos ⟨hξ, hξ1⟩ a.len a.len_pos)] at h20
    unfold r20S
    linarith
  -- the readout hidden law is a probability law
  have hm : 0 < m := by
    by_contra hm0
    have h1 := Qd.post_sum hd1 (b := 0) (by omega)
    have hm0' : m = 0 := by omega
    subst hm0'
    simp at h1
  have hcore := hH.rd4 (repW (fun _ => ⟨0, by omega⟩)) (fun _ => ⟨0, hm⟩) η
  have hWp0 : ∀ k, 0 ≤ 𝓜.Wp k := hcore.Wp_nonneg
  have hWp1 : ∑ k, 𝓜.Wp k = 1 := hcore.Wp_sum
  have hmξ : 𝓜.mξ ≠ 0 := by have := hcore.m_ge; change 2 ≤ 𝓜.mξ at this; omega
  have hLs := hLaw_sum 𝓜 ξ hWp1 hmξ hH.oth.2
  -- RD8: condition on the slot path, then (R19)
  refine le_trans ?_ (hH.r19 b₀ hb₀)
  unfold RDModel.bareRev
  apply bareE_le_of_fiber
  intro σ
  rw [fib_sum Qd hd1 σ, fib_sum Qd hd1 σ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set E := Real.exp (K.c19 b₀ * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
    Real.exp (-(b₀ * m')) * 𝓜.Wenv (repW σ) s' m' ^ 2) with hE
  calc ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ hits : Fin (t + 1) → Fin (H + 1),
          (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
            ‖MvPolynomial.aeval y (𝓜.Sb ξ (fun j => (u j).1) (fun j => (u j).2) η h hits)‖ ^ p₀
      = ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
          ∑ hits : Fin (t + 1) → Fin (H + 1),
            (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
              ‖MvPolynomial.aeval y (𝓜.Sb ξ (fun j => (u j).1) (rh u) η h hits)‖ ^ p₀ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [rh_eq]
        ring
    _ ≤ ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * E := by
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_
          (hLaw_nonneg 𝓜 hξ.le hξ1.le hWp0 hH.oth.1 h)
        exact fibre_bound (𝓜 := 𝓜) H_expect_prod_blocks hH hκ hc ⟨hξ, hξ1⟩ σ η h ht₀ ht₀1 hy hrz
          hWm hC₂₀ hϑ0 hϑlt1 hp₀.le hCp hbϑ hb2 hbp hR Hpow hCRt
    _ = E := by rw [← Finset.sum_mul, hLs, one_mul]
    _ = ∑ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
          Real.exp (K.c19 b₀ * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
            Real.exp (-(b₀ * m')) * 𝓜.Wenv (fun j => (u j).1) s' m' ^ 2) := by
        have e : ∀ u : Fin t → Letter d × Fin m, (∏ j, piS Qd σ j (u j)) *
            Real.exp (K.c19 b₀ * ∑ s' ∈ Finset.range (t + 1), ∑ m' ∈ Finset.Icc 1 (t + 1),
              Real.exp (-(b₀ * m')) * 𝓜.Wenv (fun j => (u j).1) s' m' ^ 2) =
            (∏ j, piS Qd σ j (u j)) * E := by
          intro u
          by_cases h0 : ∏ j, piS Qd σ j (u j) = 0
          · rw [h0, zero_mul, zero_mul]
          · rw [hE]
            congr 3
            refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun m' _ => ?_
            rw [Wenv_slots hH σ (fun j => (u j).1) (slot_of_prod_piS_ne Qd σ h0) (rh u) η]
        rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.sum_mul, sum_prod_piS hd1 Qd σ, one_mul]

/-- The node theorem under the name requested by the obligation plan (same statement). -/
theorem rd8_S_proof
    (H_r20_sum : ∀ {d : ℕ} (_hd : 2 ≤ d) {θ ϑ : ℝ} (_hθ : 0 < θ) (_hϑ : max θ (1 / (d : ℝ)) < ϑ)
      (_hϑ1 : ϑ < 1),
      ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
        ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
          ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ → ∀ mm : ℕ, 1 ≤ mm →
            ∀ S : Finset (ℕ × ℕ × ℕ),
              (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
              (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 *
                ((d : ℝ) ^ x.2.2)⁻¹) / pm ξ mm ≤ C₂₀ * t₀ * ϑ ^ mm)
    (H_expect_prod_blocks : ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
      [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
      (_hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (_hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
      (G : A → (∀ i, X i) → ℝ) (_hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω'),
      ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
        ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω)
    {d : ℕ} (hd : 2 ≤ d) {ϑ p₀ : ℝ} {κ c : ℚ}
    (hϑ : max (thetaW d) (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1 / Real.sqrt d) (hp₀ : 2 < p₀)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hκϑ : ∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ b₀ ξ₀ : ℝ, 0 < b₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀S : ℝ, 0 < t₀S ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀S →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            K.C19 b₀ * (2 * (n : ℝ) + 2) ^ K.C19 b₀ * Real.exp (K.C19 b₀ * T) :=
  rd8_S H_r20_sum H_expect_prod_blocks hd hϑ hϑ1 hp₀ hκ hc hκϑ

end CritFPTAS.AH.N
