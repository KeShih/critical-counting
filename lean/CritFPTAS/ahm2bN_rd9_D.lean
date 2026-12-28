import CritFPTAS.ahm2bDefs

/-!
# ahm2b node `rd9_D` (RD9): the bare `2a_H`-moment of `D = ∏_j (1 + w_j)`

Frozen statement: `AHRDNodes.lean:233` (`CritFPTAS.AH.rd9_D`, v1); design report
`formalization/reports/AHM2-design.md` §11.3 (row RD9), §11.4 (hint), §11.8 (prover log).

Source (`proof/readout.md:79–104`): "At `j` apply the trial (R17) and use `ĉ_{ax}` … For any fixed
`p ≥ 2`, conditional on the prefix up to arrival, the hidden data and the schedule, we have
`E|ĉ_{ax}|^p ≤ C_p t₀^p` (R23). … At each assigned `j` use the increment
`w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}`. It is conditionally centered over the actual slot … Its
conditional `p` and second moments sum to at most `C_p t₀² R_j⁰`. … multiply these bounds with their
predictable exponential compensators. … Cauchy–Schwarz on the mask using (B26) gives an `e^{O(L)}`
bound on the live `p/2`-norm of `D`"; binding changes (a) (one moment `q = 4a_H`, fixed before `κ`)
and (c) (through MART).

## `may_assume` used

The main theorem `N.rd9_D` (and its alias `rd9_D_proof`, the name of the round-1 prover task) is
the frozen statement preceded by **two** explicit hypotheses (design §11.2 convention, universe-safe
at `Type`):
* `H_r22_sum` — the frozen statement of R22 (`AHRDNodes.lean:150`);
* `H_mart_holder` — the frozen statement of MART-H (`AHRDNodes.lean:73`), at every `α : Type`.

`rd9_core` (RD9-CORE, also listed in `may_assume`) is **not** used: its frozen statement
quantifies the constant `C` after the alphabet types `α, β` and the length `n`
(`∀ α β d n, ∃ C, ∀ K …`), so the `C` it supplies may depend on the level `t` and on `m`, `H`;
RD9 needs a compensator constant fixed before the instance (the threshold `t₀D` is chosen before
`V, m, t, H`).  The one-step bound is therefore re-derived here from the uniform
`AHPow.one_add_rpow_le` (`rd9D_step`, constant depending on `q` only), and MART enters through
`H_mart_holder` (whose statement has no existential constant).  Report: design §11.8.

## Proof outline

1. **Mixture over the readout hidden data** (`rd9D_bareRev_eq`, `rd9D_hLaw`): `bareRev` is the
   `hLaw`-mixture of bare sums; `hLaw` is a probability law (`drawLaw`, `W`-law of `rd4`, uniform
   name phases of order `mξ ≥ 2`, `oth`).
2. **The experiment** (`rd9DKer`): chronological departures `j < t`, alphabet
   `Letter d × Fin m × Fin (H+1)`, kernel `genLaw ⊗ revHitLaw j` (a product law; no stopping is
   needed because the bare indicator and the bare mask are carried by the Hölder weight
   `rd9DVb ≤ 1`).  `rd9D_transfer`: the bare weight `mass · postW · ∏ revHitLaw` is the experiment
   law times the terminal hit law (`genLaw_eq_post`, `Fin.revPerm`, `Fin.snoc`).
3. **`D = ∏_j (1 + w_j)`** (`rd9D_Db_eq`): retained class-`D` intervals have distinct processing
   times (`admissibleDisjoint_of_subset_retained`); one processed at the terminal time carries no
   name (`names`, RD4 (c)); `w_j = ∑_x (1 − d 1{J_j = x}) β_j(r_j, x)` with
   `β_j = B_{jx} ĉ_{ax}` predictable (`rd9DBeta_past`; `locl` clauses 3 and 5).
4. **Centring** (`rd9_D_slot_center`, `rd9DKer_center`): the slot is uniform given the rank and the
   priority (swap symmetry of `Equiv.Perm (Fin d)`), so `E_j w_j = 0`; the one-step bound
   `E_j ‖1+w_j‖^q ≤ exp(A_j)` (`rd9D_step`), then MART-H at `r = 2` (`rd9D_mart_apply`).
5. **(R22) ⇒ (R23)** (`rd9DSigma_le`, `rd9D_norm_cHat_le`, `rd9D_exp_calc`, `rd9D_cHat_moment`): from
   `r18` (at the static loss `ε`), `r18hom`, LENGTH and the torus (`|u_i| = t₀`, `|z| ≤ 1`),
   `E_r |ĉ_{ax}(r)|^p ≤ 2^{p−1}(2(C₂₂+1)t₀)^p (1 + c^{1−p}/(1 − e^{−δ_p}))` for `p ∈ {2, q}`,
   `δ_p = log d − (p−1)(−log κ) − pε' > 0` (from `hq`).
6. **Compensator** (`rd9D_Z_pow_le`, `rd9D_ker_moment`): `A_j ≤ C₀ t₀² R⁰_j`,
   `R⁰_j = ∑_x |B_{jx}|²` (`bslBd`); `C₀ t₀² ≤ c₂₆` for `t₀ ≤ t₀D`; (B26) (`b26`) closes
   (`rd9D_h_bound`).

## Named inputs used (fields of `RDHyps`, all at the instance)

`r18`, `r18hom`, `length`, `names` (clause 4), `locl` (clauses 3, 5), `bslBd`, `b26`, `rd4`
(only `Wp_nonneg`, `Wp_sum`, `m_ge`), `oth`; and `K.Ok` (`Bmax ≥ 0`, `rz B ≤ 1`, `Cε ≥ 0`,
`c26 > 0`).

## Reuse

`AHPow.one_add_rpow_le`; `AHRDMart.SeqKer` (`law`, `law_nonneg`, `nonneg`, `sum_le_one`, `past`);
`AHAug.genLaw`, `genLaw_eq_post`, `sum_genLaw`, `postW`; `AHSchedule.drawLaw_nonneg`,
`drawLaw_sum_eq_one`, `admissibleDisjoint_of_subset_retained`, `SchedInterval.len_pos`;
`AHRevTable.sum_Icc_pow_mul_one_sub`, `geom_sum_le_inv_one_sub`; `AHPacket.norm_unitRoot`;
`WordsRate.thetaW_pos`, `thetaW_lt`; the proof of `rd9_D_sum_qRev_le` is adapted from the TRANSPORT
node file (`rd_transport_sum_qRev_le`, not importable).  Mathlib: `Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`,
`Real.finsetProd_rpow`, `Real.rpow_def_of_pos`, `Real.rpow_mul`, `Real.rpow_add'`,
`Real.rpow_le_rpow_of_exponent_ge`, `MvPolynomial.eval_eq'`, `Finset.prod_fiberwise`,
`Finset.sum_fiberwise_of_maps_to`, `Fin.snocEquiv`-style `Fin.snoc_init_self`, `Fin.prod_univ_castSucc`,
`Fintype.prod_sum`, `Fintype.sum_equiv`, `Equiv.sum_comp`, `Equiv.swap_apply_eq_iff`.
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

/-! ## Part A: the laws of the bare readout experiment -/

section Laws

variable {d : ℕ}

/-- The (R17) path mass `q_b` is positive. -/
theorem rd9_D_qRev_pos (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c) (b : ℕ) :
    0 < qRev d κ c b := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold qRev
  positivity

/-- Under the (R17) mass condition the path masses `q_b`, `1 ≤ b ≤ N`, sum to at most one
(adapted from the node file of TRANSPORT, `rd_transport_sum_qRev_le`). -/
theorem rd9_D_sum_qRev_le (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, qRev d κ c b ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1
  have hc1 : (c : ℝ) * ((d : ℝ) + 1) * κ ≤ (d : ℝ) * (1 - κ) := by exact_mod_cast hc.2
  set r : ℝ := (κ : ℝ) / d with hr
  have hq : ∀ b, qRev d κ c b = (c : ℝ) * r ^ b := fun b => by
    unfold qRev
    rw [hr, div_pow]
    ring
  simp_rw [hq]
  rw [← Finset.mul_sum]
  have hr0 : 0 ≤ r := by positivity
  have hκ1 : (κ : ℝ) < 1 := by exact_mod_cast hκ.2
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hd0]
    linarith
  have hg := sum_Icc_pow_mul_one_sub r N
  set S := ∑ b ∈ Finset.Icc 1 N, r ^ b
  have hpow : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have hcκ : (c : ℝ) * κ ≤ (d : ℝ) - κ := by
    nlinarith [mul_nonneg (mul_nonneg hc0.le hd0.le) hκ0.le, mul_nonneg (sub_nonneg.2 hd1) hκ0.le]
  have hcr : (c : ℝ) * r ≤ 1 - r := by
    have e1 : (c : ℝ) * r = ((c : ℝ) * κ) / d := by rw [hr]; ring
    have e2 : 1 - r = ((d : ℝ) - κ) / d := by rw [hr]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hcκ hd0.le
  have h1r : 0 < 1 - r := by linarith
  have key : (c : ℝ) * S * (1 - r) ≤ 1 * (1 - r) := by
    rw [mul_assoc, hg]
    nlinarith [mul_nonneg hc0.le hpow]
  exact le_of_mul_le_mul_right key h1r

/-- The hit-length law is nonnegative under the (R17) mass condition. -/
theorem rd9_D_revHitLaw_nonneg (hd : 2 ≤ d) {H : ℕ} {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (τ : ℕ) (b : Fin (H + 1)) :
    0 ≤ revHitLaw d H κ c τ b := by
  unfold revHitLaw
  split_ifs
  · linarith [rd9_D_sum_qRev_le hd hκ hc (min τ H)]
  · exact (rd9_D_qRev_pos hd hκ hc.1 _).le
  · exact le_rfl

/-- The hit-length law is a probability law (the no-hit outcome `b = 0` carries the rest). -/
theorem rd9_D_revHitLaw_sum {H : ℕ} {κ c : ℚ} (τ : ℕ) :
    ∑ b : Fin (H + 1), revHitLaw d H κ c τ b = 1 := by
  have e : ∀ b : Fin (H + 1), revHitLaw d H κ c τ b =
      (fun i : ℕ => (if i = 0 then 1 - ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b' else 0) +
        (if i ≠ 0 ∧ i ≤ τ then qRev d κ c i else 0)) (b : ℕ) := by
    intro b
    unfold revHitLaw
    by_cases h0 : (b : ℕ) = 0
    · simp [h0]
    · by_cases h1 : (b : ℕ) ≤ τ <;> simp [h0, h1]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (if i = 0 then 1 - ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b' else 0) +
      (if i ≠ 0 ∧ i ≤ τ then qRev d κ c i else 0)) (H + 1)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (H + 1)) 0, if_pos (by simp),
    ← Finset.sum_filter]
  have hset : (Finset.range (H + 1)).filter (fun i => i ≠ 0 ∧ i ≤ τ) = Finset.Icc 1 (min τ H) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hset]
  ring

/-- A hit of length `b ≥ 1` has probability at most `q_b`. -/
theorem rd9_D_revHitLaw_le_qRev {H : ℕ} {κ c : ℚ} (hd : 2 ≤ d) (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c)
    (τ : ℕ) (b : Fin (H + 1)) (hb : 1 ≤ (b : ℕ)) : revHitLaw d H κ c τ b ≤ qRev d κ c b := by
  unfold revHitLaw
  rw [if_neg (by omega)]
  split_ifs
  · exact le_rfl
  · exact (rd9_D_qRev_pos hd hκ hc _).le

/-- **The slot is uniform and independent of the rank** (`readout.md:98`, "conditionally centered
over the actual slot"): for every function `g` of the rank `ℓ.2` of a raw letter `ℓ = (π, i)`, the
average of `g(i)(1 − d 1{π i = x})` over all raw letters vanishes (swap symmetry). -/
theorem rd9_D_slot_center (g : Fin d → ℂ) (x : Fin d) :
    ∑ ℓ : Letter d, g ℓ.2 * (1 - (d : ℂ) * (if ℓ.1 ℓ.2 = x then 1 else 0)) = 0 := by
  set S : Fin d → ℂ := fun x => ∑ ℓ : Letter d, g ℓ.2 * (if ℓ.1 ℓ.2 = x then 1 else 0) with hS
  have hsym : ∀ x x', S x = S x' := by
    intro x x'
    simp only [hS]
    refine Fintype.sum_equiv ((Equiv.mulLeft (Equiv.swap x x')).prodCongr (Equiv.refl _)) _ _
      (fun ℓ => ?_)
    simp only [Equiv.prodCongr_apply, Equiv.coe_mulLeft, Equiv.coe_refl, Prod.map_fst,
      Prod.map_snd, id, Equiv.Perm.mul_apply]
    congr 1
    by_cases h : ℓ.1 ℓ.2 = x
    · rw [if_pos h, if_pos (by rw [h, Equiv.swap_apply_left])]
    · rw [if_neg h, if_neg]
      intro h'
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h'
      exact h h'
  have htot : ∑ x', S x' = ∑ ℓ : Letter d, g ℓ.2 := by
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq (Finset.univ) (ℓ.1 ℓ.2), if_pos (Finset.mem_univ _),
      mul_one]
  have hconst : ∑ x', S x' = (d : ℂ) * S x := by
    rw [Finset.sum_congr rfl (fun x' _ => hsym x' x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have e : ∑ ℓ : Letter d, g ℓ.2 * (1 - (d : ℂ) * (if ℓ.1 ℓ.2 = x then 1 else 0)) =
      ∑ ℓ : Letter d, g ℓ.2 - (d : ℂ) * S x := by
    simp only [hS, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  rw [e, ← hconst, htot, sub_self]

variable {m : ℕ}

/-- `genLaw` depends on the raw letter only through its rank. -/
theorem rd9_D_genLaw_rank (Qd : Quadrature d m) (ℓ : Letter d) (l : Fin m) :
    genLaw Qd ℓ l = genLaw Qd (1, ℓ.2) l := rfl

theorem rd9_D_genLaw_nonneg (Qd : Quadrature d m) (ℓ : Letter d) (l : Fin m) :
    0 ≤ genLaw Qd ℓ l := by
  rw [genLaw_eq_post]
  exact mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)

/-- The generative law of (letter, priority) is a probability law. -/
theorem rd9_D_sum_genLaw (Qd : Quadrature d m) (hd : 1 ≤ d) :
    ∑ ℓ : Letter d, ∑ l, genLaw Qd ℓ l = 1 := by
  simp_rw [sum_genLaw Qd hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  unfold mass
  have h : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h ⊢
  rw [pow_one, mul_inv_cancel₀ h]

end Laws

/-! ## Part B: the sequential experiment over the chronological departures -/

section Experiment

variable {d m H : ℕ}

/-- The alphabet of one chronological departure: (raw letter, priority, reverse-trial hit length). -/
abbrev RD9Alph (d m H : ℕ) := Letter d × Fin m × Fin (H + 1)

/-- **The bare readout experiment** (`readout.md:68`, "live moments also integrate the hidden and
trial variables"): at the chronological departure `j` the (letter, priority) pair is drawn with
the generative law `genLaw` and the hit length of the reverse trial with `revHitLaw j`,
independently. (No stopping is needed: the bare indicator is carried by the Hölder weight.) -/
noncomputable def rd9DKer (Qd : Quadrature d m) (hd : 2 ≤ d) (H : ℕ) {κ c : ℚ}
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (t : ℕ) :
    SeqKer (RD9Alph d m H) t where
  κ := fun j _ a => genLaw Qd a.1 a.2.1 * revHitLaw d H κ c j a.2.2
  nonneg := fun j _ a =>
    mul_nonneg (rd9_D_genLaw_nonneg Qd _ _) (rd9_D_revHitLaw_nonneg hd hκ hc _ _)
  sum_le_one := fun j _ => by
    rw [Fintype.sum_prod_type]
    have e : ∀ ℓ : Letter d, ∑ y : Fin m × Fin (H + 1),
        genLaw Qd (ℓ, y).1 (ℓ, y).2.1 * revHitLaw d H κ c j (ℓ, y).2.2 =
        ∑ l, genLaw Qd ℓ l := by
      intro ℓ
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only
      rw [← Finset.mul_sum, rd9_D_revHitLaw_sum, mul_one]
    simp_rw [e]
    rw [rd9_D_sum_genLaw Qd (by omega)]
  past := fun _ _ _ _ => rfl

/-- The word of an experiment outcome (word index `i` = chronological departure `t − 1 − i`). -/
def rd9DW {t : ℕ} (ω : Fin t → RD9Alph d m H) : Word d t := fun i => (ω (Fin.rev i)).1

/-- The priority draw of an experiment outcome. -/
def rd9DRho {t : ℕ} (ω : Fin t → RD9Alph d m H) : Fin t → Fin m := fun i => (ω (Fin.rev i)).2.1

/-- The hit lengths of an experiment outcome, with the terminal hit `b` appended. -/
def rd9DHits {t : ℕ} (ω : Fin t → RD9Alph d m H) (b : Fin (H + 1)) : Fin (t + 1) → Fin (H + 1) :=
  Fin.snoc (α := fun _ => Fin (H + 1)) (fun k => (ω k).2.2) b

theorem rd9DW_letterAt {t : ℕ} (ω : Fin t → RD9Alph d m H) (k : Fin t) :
    letterAt (rd9DW ω) k = (ω k).1 := by
  simp [letterAt, rd9DW, Fin.rev_rev]

theorem rd9DRho_rev {t : ℕ} (ω : Fin t → RD9Alph d m H) (k : Fin t) :
    rd9DRho ω (Fin.rev k) = (ω k).2.1 := by
  simp [rd9DRho, Fin.rev_rev]

theorem rd9DHits_castSucc {t : ℕ} (ω : Fin t → RD9Alph d m H) (b : Fin (H + 1)) (k : Fin t) :
    rd9DHits ω b (Fin.castSucc k) = (ω k).2.2 := by
  simp [rd9DHits]

theorem rd9DHits_last {t : ℕ} (ω : Fin t → RD9Alph d m H) (b : Fin (H + 1)) :
    rd9DHits ω b (Fin.last t) = b := by
  simp [rd9DHits]

/-- The decoding is a bijection onto (words, priorities, hit lengths). -/
def rd9DEquiv (d m H t : ℕ) :
    (Fin t → RD9Alph d m H) × Fin (H + 1) ≃
      Word d t × (Fin t → Fin m) × (Fin (t + 1) → Fin (H + 1)) where
  toFun p := (rd9DW p.1, rd9DRho p.1, rd9DHits p.1 p.2)
  invFun q := (fun k => (q.1 (Fin.rev k), q.2.1 (Fin.rev k), q.2.2 (Fin.castSucc k)),
    q.2.2 (Fin.last t))
  left_inv p := by
    obtain ⟨ω, b⟩ := p
    simp only [rd9DW, rd9DRho, rd9DHits, Fin.rev_rev, Fin.snoc_castSucc, Fin.snoc_last]
  right_inv q := by
    obtain ⟨w, ρ, hits⟩ := q
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp [rd9DW, Fin.rev_rev]
    · simp [rd9DRho, Fin.rev_rev]
    · exact Fin.snoc_init_self (α := fun _ => Fin (H + 1)) hits

/-- The bare weight of a decoded outcome is the experiment law times the terminal hit law. -/
theorem rd9D_weight (Qd : Quadrature d m) (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ}
    (ω : Fin t → RD9Alph d m H) (b : Fin (H + 1)) :
    mass d t * postW Qd (rd9DW ω) (rd9DRho ω) *
        ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (rd9DHits ω b τ) =
      (rd9DKer Qd hd H hκ hc t).law ω * revHitLaw d H κ c t b := by
  have h1 : ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (rd9DHits ω b τ) =
      (∏ k : Fin t, revHitLaw d H κ c k (ω k).2.2) * revHitLaw d H κ c t b := by
    rw [Fin.prod_univ_castSucc]
    simp only [rd9DHits_castSucc, rd9DHits_last, Fin.val_castSucc, Fin.val_last]
  have h2 : mass d t * postW Qd (rd9DW ω) (rd9DRho ω) = ∏ k : Fin t, genLaw Qd (ω k).1 (ω k).2.1 := by
    have hm : mass d t = ∏ _i : Fin t, mass d 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      unfold mass
      rw [pow_one]
    rw [hm]
    unfold postW
    rw [← Finset.prod_mul_distrib]
    simp_rw [← genLaw_eq_post]
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp [rd9DW, rd9DRho])
  rw [h1, h2, SeqKer.law]
  simp only [rd9DKer]
  rw [Finset.prod_mul_distrib]
  ring


/-- **Transfer**: the bare sum over (words, priorities, hit lengths) is the expectation over the
sequential experiment and the terminal hit. -/
theorem rd9D_transfer (Qd : Quadrature d m) (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ}
    (F : Word d t → (Fin t → Fin m) → (Fin (t + 1) → Fin (H + 1)) → ℝ) :
    ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          F w ρ hits =
      ∑ ω : Fin t → RD9Alph d m H, ∑ b : Fin (H + 1),
        (rd9DKer Qd hd H hκ hc t).law ω * revHitLaw d H κ c t b *
          F (rd9DW ω) (rd9DRho ω) (rd9DHits ω b) := by
  set G : Word d t × (Fin t → Fin m) × (Fin (t + 1) → Fin (H + 1)) → ℝ := fun q =>
    mass d t * postW Qd q.1 q.2.1 * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (q.2.2 τ)) *
      F q.1 q.2.1 q.2.2 with hG
  have e1 := Equiv.sum_comp (rd9DEquiv d m H t) G
  calc _ = ∑ q, G q := by simp only [hG, Fintype.sum_prod_type]
    _ = ∑ p, G (rd9DEquiv d m H t p) := e1.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hG, rd9DEquiv, Equiv.coe_fn_mk]
      rw [rd9D_weight Qd hd hκ hc ω b]

end Experiment

section BareForm

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- The bare indicator times the bare mask. -/
noncomputable def rd9DVb (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) : ℝ :=
  (if (P.bareRun w).isSome then 1 else 0) * maskBare P n T w

theorem rd9DVb_nonneg (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    0 ≤ rd9DVb P n T w := by
  unfold rd9DVb maskBare
  split_ifs <;> norm_num

theorem rd9DVb_le_one (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    rd9DVb P n T w ≤ 1 := by
  unfold rd9DVb maskBare
  split_ifs <;> norm_num

/-- `bareE` in normal form. -/
theorem rd9D_bareE_eq (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (f : Word d t → (Fin t → Fin m) → ℝ) :
    bareE P Qd n T t f = ∑ w : Word d t, ∑ ρ, rd9DVb P n T w * mass d t * postW Qd w ρ * f w ρ := by
  unfold bareE rd9DVb
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : (P.bareRun w).isSome
  · rw [if_pos hw, if_pos hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  · rw [if_neg hw, if_neg hw]
    simp

end BareForm

/-! ## Part C: the generic one-step bound and MART-H at `r = 2` -/

section MartStep

/-- **The one-step bound** (`readout.md:102`, "the conditional expectation of `|1+w_j|^p` is at most
`exp(C_p t₀² R_j⁰)`" in its centred form): for a sub-probability vector `π` and a centred
increment `Z`, `E‖1+Z‖^q ≤ exp(C E(‖Z‖² + ‖Z‖^q))`, with `C` of `AHPow.one_add_rpow_le`. -/
theorem rd9D_step {α : Type*} [Fintype α] (π : α → ℝ) (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a ≤ 1) (Z : α → ℂ) (hcent : ∑ a, (π a : ℂ) * Z a = 0) {q C : ℝ}
    (hC : ∀ z : ℂ, ‖1 + z‖ ^ q ≤ 1 + q * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ q)) :
    ∑ a, π a * ‖1 + Z a‖ ^ q ≤
      Real.exp (C * ∑ a, π a * (‖Z a‖ ^ (2 : ℝ) + ‖Z a‖ ^ q)) := by
  have hre : ∑ a, π a * (Z a).re = 0 := by
    have h := congrArg Complex.re hcent
    rw [Complex.re_sum] at h
    simpa [Complex.re_ofReal_mul] using h
  calc ∑ a, π a * ‖1 + Z a‖ ^ q
      ≤ ∑ a, π a * (1 + q * (Z a).re + C * (‖Z a‖ ^ (2 : ℝ) + ‖Z a‖ ^ q)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hC _) (hπ0 a)
    _ = ∑ a, π a + q * ∑ a, π a * (Z a).re +
          C * ∑ a, π a * (‖Z a‖ ^ (2 : ℝ) + ‖Z a‖ ^ q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ 1 + C * ∑ a, π a * (‖Z a‖ ^ (2 : ℝ) + ‖Z a‖ ^ q) := by
        rw [hre, mul_zero, add_zero]
        linarith
    _ ≤ _ := by
        have := Real.add_one_le_exp (C * ∑ a, π a * (‖Z a‖ ^ (2 : ℝ) + ‖Z a‖ ^ q))
        linarith

variable {d m H : ℕ}

/-- The increment at a step from its slot multipliers: `Z = ∑_x (1 − d 1{slot = x}) β(r, x)`. -/
noncomputable def rd9DZ {t : ℕ} (β : Fin t → (Fin t → RD9Alph d m H) → Fin (H + 1) → Fin d → ℂ)
    (j : Fin t) (ω : Fin t → RD9Alph d m H) (a : RD9Alph d m H) : ℂ :=
  ∑ x, (1 - (d : ℂ) * (if a.1.1 a.1.2 = x then 1 else 0)) * β j ω a.2.2 x

/-- The experiment kernel is centred on every increment of the form `rd9DZ`. -/
theorem rd9DKer_center (Qd : Quadrature d m) (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ} (j : Fin t)
    (ω : Fin t → RD9Alph d m H) (g : Fin (H + 1) → Fin d → ℂ) :
    ∑ a : RD9Alph d m H, (((rd9DKer Qd hd H hκ hc t).κ j ω a : ℝ) : ℂ) *
      ∑ x, (1 - (d : ℂ) * (if a.1.1 a.1.2 = x then 1 else 0)) * g a.2.2 x = 0 := by
  simp only [rd9DKer]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun lr _ => ?_
  have hx : ∀ x, ∑ ℓ : Letter d, ((genLaw Qd ℓ lr.1 * revHitLaw d H κ c j lr.2 : ℝ) : ℂ) *
      ((1 - (d : ℂ) * (if ℓ.1 ℓ.2 = x then 1 else 0)) * g lr.2 x) = 0 := by
    intro x
    have h0 := rd9_D_slot_center (fun i => ((genLaw Qd (1, i) lr.1 : ℝ) : ℂ)) x
    calc _ = ((revHitLaw d H κ c j lr.2 : ℝ) : ℂ) * g lr.2 x *
          ∑ ℓ : Letter d, ((genLaw Qd (1, ℓ.2) lr.1 : ℝ) : ℂ) *
            (1 - (d : ℂ) * (if ℓ.1 ℓ.2 = x then 1 else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [rd9_D_genLaw_rank Qd ℓ lr.1]
          push_cast
          ring
      _ = 0 := by rw [h0, mul_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun x _ => hx x


/-- **MART-H at `r = 2`, `V` = any nonnegative weight** (G8 S2; `readout.md:102–104`, "multiply these
bounds with their predictable exponential compensators … Cauchy–Schwarz on the mask"): on the bare
readout experiment, with predictable slot multipliers `β`, the `1/2`-power of the product of
`‖1+w_j‖^q` has weighted expectation at most the square root of the weighted expectation of the
exponential compensator. -/
theorem rd9D_mart_apply
    (H_mart_holder : ∀ {α : Type} [Fintype α] {n : ℕ} (K : SeqKer α n)
      (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    (Qd : Quadrature d m) (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ}
    (β : Fin t → (Fin t → RD9Alph d m H) → Fin (H + 1) → Fin d → ℂ)
    (hβ : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → β j ω = β j ω') {q C : ℝ}
    (hC : ∀ z : ℂ, ‖1 + z‖ ^ q ≤ 1 + q * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ q))
    (Vf : (Fin t → RD9Alph d m H) → ℝ) (hV : ∀ ω, 0 ≤ Vf ω) :
    ∑ ω, (rd9DKer Qd hd H hκ hc t).law ω *
        (Vf ω * ∏ j, (‖1 + rd9DZ β j ω (ω j)‖ ^ q) ^ (1 / (2 : ℝ))) ≤
      (∑ ω, (rd9DKer Qd hd H hκ hc t).law ω * (Vf ω ^ (2 : ℝ) *
        Real.exp (∑ j, C * ∑ a, (rd9DKer Qd hd H hκ hc t).κ j ω a *
          (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q)))) ^ (1 / (2 : ℝ)) := by
  set K := rd9DKer Qd hd H hκ hc t with hKdef
  have hZp : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → rd9DZ β j ω = rd9DZ β j ω' := by
    intro j ω ω' h
    funext a
    unfold rd9DZ
    rw [hβ j ω ω' h]
  have h := H_mart_holder K (fun j ω => ‖1 + rd9DZ β j ω (ω j)‖ ^ q)
    (fun j ω => C * ∑ a, K.κ j ω a * (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))
    (fun j ω => Real.rpow_nonneg (norm_nonneg _) q)
    (fun j ω ω' hω => by
      rw [hZp j ω ω' (fun i hi => hω i hi.le), hω j le_rfl])
    (fun j ω ω' hω => by
      rw [hZp j ω ω' hω, K.past j ω ω' hω])
    (fun j ω => by
      simp only [Function.update_self]
      have hu' : ∀ a, rd9DZ β j (Function.update ω j a) a = rd9DZ β j ω a := fun a => by
        rw [hZp j (Function.update ω j a) ω fun i hi => Function.update_of_ne (ne_of_lt hi) a ω]
      simp_rw [hu']
      exact rd9D_step (K.κ j ω) (K.nonneg j ω) (K.sum_le_one j ω) (rd9DZ β j ω)
        (rd9DKer_center Qd hd hκ hc j ω (β j ω)) hC)
    Vf hV (r := 2) (by norm_num)
  have e1 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  have e3 : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [e1, e2, e3] at h
  simpa only [one_mul] using h

end MartStep


/-! ## Part D: the class-D product on the experiment -/

section Model

/-- The retained class-`D` intervals with processing time `τ`. -/
def rd9DSet {t H : ℕ} (s : Fin (t + 1) → Draw H) (τ : Fin (t + 1)) :
    Finset (SchedInterval (t + 1) H) :=
  (retained s).filter (fun a => a.cls = true ∧ procTime a = τ)

/-- The processing time of a class-`D` interval is one of its times (`start + off`, `off < len`). -/
theorem rd9D_procTime_mem {t H : ℕ} (a : SchedInterval (t + 1) H) (hcls : a.cls = true) :
    ((procTime a : Fin (t + 1)) : ℕ) ∈ a.times := by
  have h1 : a.off < a.len := a.data.2.2
  have h2 : ((procTime a : Fin (t + 1)) : ℕ) = a.start + a.off := by
    simp [procTime, hcls]
  unfold SchedInterval.times
  rw [h2, Finset.mem_Ico]
  omega

/-- At most one retained class-`D` interval is processed at a given time (retained intervals are
disjoint, `readout.md:11`; `AHSchedule.admissibleDisjoint_of_subset_retained`). -/
theorem rd9DSet_card {t H : ℕ} (s : Fin (t + 1) → Draw H) (τ : Fin (t + 1)) :
    (rd9DSet s τ).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha a' ha' => ?_
  simp only [rd9DSet, Finset.mem_filter] at ha ha'
  by_contra hne
  have hdis := (admissibleDisjoint_of_subset_retained (subset_refl (retained s))).2 ha.1 ha'.1 hne
  have h1 := rd9D_procTime_mem a ha.2.1
  have h2 := rd9D_procTime_mem a' ha'.2.1
  rw [ha.2.2, ← ha'.2.2] at h1
  exact Finset.disjoint_left.1 hdis h1 h2

/-- `∏_{a∈s}(1 + g a) = 1 + ∑_{a∈s} g a` when `s` has at most one element. -/
theorem rd9D_prod_one_add {ι M : Type*} [CommRing M] (s : Finset ι) (hs : s.card ≤ 1)
    (g : ι → M) : ∏ a ∈ s, (1 + g a) = 1 + ∑ a ∈ s, g a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with h0 | h1
  · rw [Finset.card_eq_zero.1 h0]
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    simp

variable {d m H : ℕ}

theorem rd9D_slotChron {t : ℕ} (ω : Fin t → RD9Alph d m H) (j : Fin t) :
    slotChron (rd9DW ω) (j : ℕ) = some ((ω j).1.1 (ω j).1.2) := by
  unfold slotChron
  rw [dif_pos j.isLt]
  simp [rd9DW_letterAt]

variable {V : Type} [Fintype V] [DecidableEq V] {P : DirectedProblem V d} {Qd : Quadrature d m}
  {t Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- `ĉ_{ax}` reads the hit lengths only at the processing time of `a`. -/
theorem rd9D_cHat_hits (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits hits' : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) (x : Fin d)
    (hh : hits (procTime a) = hits' (procTime a)) :
    𝓜.cHat ξ w ρ η h hits a x = 𝓜.cHat ξ w ρ η h hits' a x := by
  unfold RDModel.cHat
  simp only [hh]

/-- **The slot multipliers `β_j(ω, r, x) = B_{jx} ĉ_{ax}(r)`** at the retained class-`D` interval
processed at the chronological departure `j` (`readout.md:100`), `0` if there is none. -/
noncomputable def rd9DBeta (ξ : ℝ) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (j : Fin t)
    (ω : Fin t → RD9Alph d m H) (r : Fin (H + 1)) (x : Fin d) : ℂ :=
  𝓜.Bsl (rd9DW ω) j x * ∑ a ∈ rd9DSet h.1 (Fin.castSucc j),
    MvPolynomial.aeval y (𝓜.cHat ξ (rd9DW ω) (rd9DRho ω) η h (fun _ => r) a x)

variable {𝓜} {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- A retained class-`D` interval processed at the terminal time carries no name (RD4 (c): a `D`
pivot is a real departure), so its increment vanishes. -/
theorem rd9D_wD_last (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H)
    (ha : a ∈ rd9DSet h.1 (Fin.last t)) : 𝓜.wD ξ w ρ η h hits a = 0 := by
  simp only [rd9DSet, Finset.mem_filter] at ha
  have hnames : 𝓜.namesOf a = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun nm hnm => ?_
    have hiv : 𝓜.nIv nm = some a := (Finset.mem_filter.1 hnm).2
    have hlt := ((hH.names nm).1 a hiv).2.2.2 ha.2.1
    rw [ha.2.2, Fin.val_last] at hlt
    exact lt_irrefl _ hlt
  unfold RDModel.wD RDModel.cHat
  simp [hnames]

/-- **`D = ∏_j (1 + w_j)` on the experiment** (`readout.md:102`): the class-`D` product at the
decoded outcome is the product over the chronological departures of `1 + w_j`, with
`w_j = ∑_x (1 − d 1{J_j = x}) β_j(r_j, x)`. -/
theorem rd9D_Db_eq (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (ω : Fin t → RD9Alph d m H) (b : Fin (H + 1)) :
    MvPolynomial.aeval y (𝓜.Db ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b)) =
      ∏ j : Fin t, (1 + rd9DZ (rd9DBeta 𝓜 ξ η h y) j ω (ω j)) := by
  unfold RDModel.Db
  rw [map_prod]
  simp only [map_add, map_one]
  rw [← Finset.prod_fiberwise _ procTime, Fin.prod_univ_castSucc]
  simp only [Finset.filter_filter]
  have hlast : ∏ a ∈ (retained h.1).filter (fun a => a.cls = true ∧ procTime a = Fin.last t),
      (1 + MvPolynomial.aeval y (𝓜.wD ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b) a)) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    rw [rd9D_wD_last hd hH _ _ η h _ a ha, map_zero, add_zero]
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  change ∏ a ∈ rd9DSet h.1 (Fin.castSucc j),
    (1 + MvPolynomial.aeval y (𝓜.wD ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b) a)) = _
  rw [rd9D_prod_one_add _ (rd9DSet_card h.1 (Fin.castSucc j))]
  congr 1
  -- the sum over the (at most one) interval processed at `j`
  have hw : ∀ a ∈ rd9DSet h.1 (Fin.castSucc j),
      MvPolynomial.aeval y (𝓜.wD ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b) a) =
      ∑ x, (1 - (d : ℂ) * (if (ω j).1.1 (ω j).1.2 = x then 1 else 0)) *
        (𝓜.Bsl (rd9DW ω) j x * MvPolynomial.aeval y
          (𝓜.cHat ξ (rd9DW ω) (rd9DRho ω) η h (fun _ => (ω j).2.2) a x)) := by
    intro a ha
    simp only [rd9DSet, Finset.mem_filter] at ha
    have hp : ((procTime a : Fin (t + 1)) : ℕ) = (j : ℕ) := by rw [ha.2.2, Fin.val_castSucc]
    unfold RDModel.wD
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, hp, rd9D_slotChron,
      rd9D_cHat_hits 𝓜 ξ _ _ η h (rd9DHits ω b) (fun _ => (ω j).2.2) a x
        (by rw [ha.2.2, rd9DHits_castSucc])]
    simp only [Option.some.injEq]
    ring
  rw [Finset.sum_congr rfl hw, Finset.sum_comm]
  unfold rd9DZ rd9DBeta
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Predictability of the slot multipliers** (`readout.md:72`, "All static terminal slot values
`B_{jx}` … are known up to arrival there"; RDHyps `locl` clauses 3 and 5). -/
theorem rd9DBeta_past (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (j : Fin t) (ω ω' : Fin t → RD9Alph d m H)
    (hω : ∀ i, i < j → ω i = ω' i) : rd9DBeta 𝓜 ξ η h y j ω = rd9DBeta 𝓜 ξ η h y j ω' := by
  have hL := hH.locl (rd9DW ω) (rd9DW ω') (rd9DRho ω) (rd9DRho ω') η
  have hB : ∀ x, 𝓜.Bsl (rd9DW ω) j x = 𝓜.Bsl (rd9DW ω') j x := by
    refine hL.2.2.1 j (fun τ hτ => ?_)
    have hτt : τ < t := lt_trans hτ j.isLt
    have e1 := rd9D_slotChron ω ⟨τ, hτt⟩
    have e2 := rd9D_slotChron ω' ⟨τ, hτt⟩
    simp only at e1 e2
    rw [e1, e2, hω ⟨τ, hτt⟩ (by rw [Fin.lt_def]; exact hτ)]
  have hC : ∀ (r : Fin (H + 1)) (x : Fin d), ∀ a ∈ rd9DSet h.1 (Fin.castSucc j),
      𝓜.cHat ξ (rd9DW ω) (rd9DRho ω) η h (fun _ => r) a x =
        𝓜.cHat ξ (rd9DW ω') (rd9DRho ω') η h (fun _ => r) a x := by
    intro r x a ha
    simp only [rd9DSet, Finset.mem_filter] at ha
    unfold RDModel.cHat
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun nm hnm => ?_)
    have hiv : 𝓜.nIv nm = some a :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hnm).1).2
    have hcoef : 𝓜.coef (rd9DW ω) (rd9DRho ω) η nm = 𝓜.coef (rd9DW ω') (rd9DRho ω') η nm := by
      refine hL.2.2.2.2 nm a hiv ha.2.1 fun k hk => ?_
      have hkj : k < j := by
        rw [Fin.lt_def]
        rw [ha.2.2, Fin.val_castSucc] at hk
        exact hk
      rw [rd9DW_letterAt, rd9DW_letterAt, rd9DRho_rev, rd9DRho_rev, hω k hkj]
      exact ⟨rfl, rfl⟩
    rw [hcoef]
  funext r x
  unfold rd9DBeta
  rw [hB x]
  exact congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun a ha => by rw [hC r x a ha])

end Model

/-! ## Part E: the moment bounds (R22) ⇒ (R23) ⇒ compensator `≤ C t₀² R⁰_j` -/

section Moments

/-- Evaluation on the readout torus: a polynomial whose monomials have `u`-degree `k` and no `v`,
`e` degree has value at most `t₀^k` times its coefficient `ℓ¹` norm (`|z| = r_z ≤ 1`). -/
theorem rd9D_norm_aeval_le (p : RPol) (k : ℕ) {t₀ : ℝ} (y : Fin 6 → ℂ)
    (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    (hp : ∀ μ ∈ p.support, uDeg μ = k ∧ μ 4 = 0 ∧ μ 5 = 0) :
    ‖MvPolynomial.aeval y p‖ ≤ t₀ ^ k * l1Norm p := by
  have ht₀ : 0 ≤ t₀ := by rw [← hy0 0 (by norm_num)]; exact norm_nonneg _
  rw [show MvPolynomial.aeval y p = MvPolynomial.eval y p from rfl, MvPolynomial.eval_eq']
  unfold l1Norm
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
  obtain ⟨hk, h4, h5⟩ := hp μ hμ
  rw [norm_mul, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Fin.prod_univ_six]
  simp only [norm_pow]
  rw [hy0 0 (by norm_num), hy0 1 (by norm_num), hy0 2 (by norm_num), h4, h5, pow_zero, pow_zero,
    mul_one, mul_one]
  have h3 : ‖y 3‖ ^ μ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy3
  have hk' : t₀ ^ μ 0 * t₀ ^ μ 1 * t₀ ^ μ 2 = t₀ ^ k := by
    rw [← pow_add, ← pow_add, ← hk]
    rfl
  rw [hk']
  calc t₀ ^ k * ‖y 3‖ ^ μ 3 ≤ t₀ ^ k * 1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg ht₀ _)
    _ = t₀ ^ k := mul_one _


/-- **The exponent bookkeeping of (R23)** (`readout.md:86–96`; the `G` term's exponent
`−p(b−ε')(m−G) + [−log d − (p−1) log κ + pε']G`): for `1 ≤ r ≤ m`,
`q_r (q_r^{-1} A e^{−b(m−r)+ε'm} d^{−r})^p ≤ c^{1−p} A^p e^{−rδ}` whenever
`δ ≤ log d − (p−1)(−log κ) − pε'`. -/
theorem rd9D_exp_calc {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1) (hc0 : 0 < c)
    {p δ b ε' A : ℝ} (hp : 1 ≤ p) (hδp : δ ≤ Real.log d - (p - 1) * (-Real.log κ) - p * ε')
    (hε'b : ε' ≤ b) (hA : 0 < A) (r mm : ℕ) (hrm : r ≤ mm) :
    qRev d κ c r * ((qRev d κ c r)⁻¹ *
        (A * Real.exp (-b * ((mm : ℝ) - r) + ε' * mm) * ((d : ℝ) ^ r)⁻¹)) ^ p ≤
      (c : ℝ) ^ (1 - p) * A ^ p * Real.exp (-(r * δ)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hκR : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hQ := rd9_D_qRev_pos hd hκ hc0 r
  set Q := qRev d κ c r with hQdef
  set β := A * Real.exp (-b * ((mm : ℝ) - r) + ε' * mm) * ((d : ℝ) ^ r)⁻¹ with hβdef
  have hβ : 0 < β := by positivity
  have hlogQ : Real.log Q = Real.log c + r * Real.log κ - r * Real.log d := by
    rw [hQdef]
    unfold qRev
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlogβ : Real.log β = Real.log A + (-b * ((mm : ℝ) - r) + ε' * mm) - r * Real.log d := by
    rw [hβdef, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_inv, Real.log_pow]
    ring
  rw [Real.rpow_def_of_pos (by positivity : 0 < Q⁻¹ * β), Real.rpow_def_of_pos hcR,
    Real.rpow_def_of_pos hA, Real.log_mul (by positivity) (by positivity), Real.log_inv]
  conv_lhs => rw [← Real.exp_log hQ]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [hlogQ, hlogβ]
  have h1 : (r : ℝ) * ((1 - p) * Real.log κ - Real.log d + δ + p * ε') ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (by linarith)
  have hrm' : (r : ℝ) ≤ mm := by exact_mod_cast hrm
  have h2 : 0 ≤ p * (b - ε') * ((mm : ℝ) - r) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have key : Real.log c + r * Real.log κ - r * Real.log d +
      (-(Real.log c + r * Real.log κ - r * Real.log d) +
        (Real.log A + (-b * ((mm : ℝ) - r) + ε' * mm) - r * Real.log d)) * p =
      Real.log c * (1 - p) + Real.log A * p + -(r * δ) +
        (r : ℝ) * ((1 - p) * Real.log κ - Real.log d + δ + p * ε') -
        p * (b - ε') * ((mm : ℝ) - r) := by ring
  rw [Real.log_exp, key]
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- The value of `ĉ_{ax}` at the hit length `r`. -/
theorem rd9D_aeval_cHat (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (y : Fin 6 → ℂ) (r : Fin (H + 1)) (a : SchedInterval (t + 1) H) (x : Fin d) :
    MvPolynomial.aeval y (𝓜.cHat ξ w ρ η h (fun _ => r) a x) =
      ((pm ξ a.len : ℝ) : ℂ)⁻¹ * ∑ nm ∈ (𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.D x),
        (if (𝓜.nShape nm).2.2 = 0 then 1 else if (r : ℕ) = (𝓜.nShape nm).2.2 then
          ((qRev d κ c (𝓜.nShape nm).2.2 : ℝ) : ℂ)⁻¹ else 0) *
        (MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)) := by
  unfold RDModel.cHat
  rw [map_mul, map_sum, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun nm _ => ?_
  rw [map_mul, map_mul, map_add, map_one, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  congr 1
  split_ifs <;> simp

/-- The gap-`G` part `σ_G = p_m^{-1} ∑_{D x-names of gap G} 2|c_n(y)|` of `ĉ_{ax}`. -/
noncomputable def rd9DSigma (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (y : Fin 6 → ℂ) (a : SchedInterval (t + 1) H) (x : Fin d) (G : ℕ) : ℝ :=
  (pm ξ a.len)⁻¹ * ∑ nm ∈ ((𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.D x)).filter
    (fun nm => (𝓜.nShape nm).2.2 = G), 2 * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖

theorem rd9DSigma_nonneg {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (y : Fin 6 → ℂ) (a : SchedInterval (t + 1) H) (x : Fin d) (G : ℕ) :
    0 ≤ rd9DSigma 𝓜 ξ w ρ η y a x G := by
  unfold rd9DSigma
  have hpm : 0 < pm ξ a.len := by
    unfold pm
    have := a.len_pos
    have h1 : 0 < 1 - ξ := by linarith
    positivity
  exact mul_nonneg (inv_nonneg.2 hpm.le)
    (Finset.sum_nonneg fun nm _ => mul_nonneg (by norm_num) (norm_nonneg _))

/-- **`|ĉ_{ax}(r)| ≤ σ_0 + 1{r ≥ 1} q_r^{-1} σ_r`** (`readout.md:80–86`). -/
theorem rd9D_norm_cHat_le (hd : 2 ≤ d) (hκ : 0 < κ ∧ κ < 1) (hc0 : 0 < c) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (y : Fin 6 → ℂ)
    (r : Fin (H + 1)) (a : SchedInterval (t + 1) H) (x : Fin d) :
    ‖MvPolynomial.aeval y (𝓜.cHat ξ w ρ η h (fun _ => r) a x)‖ ≤
      rd9DSigma 𝓜 ξ w ρ η y a x 0 +
        (if 1 ≤ (r : ℕ) then (qRev d κ c r)⁻¹ * rd9DSigma 𝓜 ξ w ρ η y a x r else 0) := by
  have hpm : 0 < pm ξ a.len := by
    unfold pm
    have := a.len_pos
    have h1 : 0 < 1 - ξ := by linarith
    positivity
  set N := (𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.D x) with hN
  set u : 𝓜.Name → ℝ := fun nm => 2 * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖ with hu
  have hu0 : ∀ nm, 0 ≤ u nm := fun nm => mul_nonneg (by norm_num) (norm_nonneg _)
  rw [rd9D_aeval_cHat, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpm.le]
  -- pointwise bound on the summands
  have hpt : ∀ nm ∈ N, ‖(if (𝓜.nShape nm).2.2 = 0 then (1 : ℂ) else
        if (r : ℕ) = (𝓜.nShape nm).2.2 then ((qRev d κ c (𝓜.nShape nm).2.2 : ℝ) : ℂ)⁻¹ else 0) *
        (MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm))‖ ≤
      (if (𝓜.nShape nm).2.2 = 0 then u nm else 0) +
        (if 1 ≤ (r : ℕ) ∧ (𝓜.nShape nm).2.2 = r then (qRev d κ c r)⁻¹ * u nm else 0) := by
    intro nm _
    have hξn : ‖1 + 𝓜.ξof h nm‖ ≤ 2 := by
      calc ‖1 + 𝓜.ξof h nm‖ ≤ ‖(1 : ℂ)‖ + ‖𝓜.ξof h nm‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, RDModel.ξof, norm_unitRoot]; norm_num
    have hcu : ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm) * (1 + 𝓜.ξof h nm)‖ ≤ u nm := by
      rw [norm_mul, hu]
      simp only
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hξn (norm_nonneg _)
    rw [norm_mul]
    by_cases hG : (𝓜.nShape nm).2.2 = 0
    · rw [if_pos hG, if_pos hG, norm_one, one_mul]
      have : 0 ≤ (if 1 ≤ (r : ℕ) ∧ (𝓜.nShape nm).2.2 = r then (qRev d κ c r)⁻¹ * u nm else 0) := by
        split_ifs
        · exact mul_nonneg (inv_nonneg.2 (rd9_D_qRev_pos hd hκ hc0 _).le) (hu0 nm)
        · exact le_rfl
      linarith
    · rw [if_neg hG, if_neg hG, zero_add]
      by_cases hr : (r : ℕ) = (𝓜.nShape nm).2.2
      · rw [if_pos hr, if_pos ⟨by omega, hr.symm⟩, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (rd9_D_qRev_pos hd hκ hc0 _).le, ← hr]
        exact mul_le_mul_of_nonneg_left hcu (inv_nonneg.2 (rd9_D_qRev_pos hd hκ hc0 _).le)
      · rw [if_neg hr, norm_zero, zero_mul]
        split_ifs
        · exact mul_nonneg (inv_nonneg.2 (rd9_D_qRev_pos hd hκ hc0 _).le) (hu0 nm)
        · exact le_rfl
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt))
    (inv_nonneg.2 hpm.le)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, mul_add]
  unfold rd9DSigma
  congr 1
  by_cases hr : 1 ≤ (r : ℕ)
  · rw [if_pos hr]
    have e : ∀ nm ∈ N, (if 1 ≤ (r : ℕ) ∧ (𝓜.nShape nm).2.2 = r then (qRev d κ c r)⁻¹ * u nm
        else 0) = if (𝓜.nShape nm).2.2 = r then (qRev d κ c r)⁻¹ * u nm else 0 := by
      intro nm _
      simp [hr]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, ← Finset.mul_sum]
    ring
  · rw [if_neg hr]
    rw [Finset.sum_eq_zero (fun nm _ => if_neg (fun h' => hr h'.1)), mul_zero]


/-- Two-term power mean: `(a + b)^p ≤ 2^{p−1}(a^p + b^p)` for `a, b ≥ 0`, `p ≥ 1`. -/
theorem rd9D_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin 2)))
    (f := ![a, b]) hp (fun i _ => by fin_cases i <;> simp [ha, hb])
  simpa [Fin.sum_univ_two] using h

variable {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **(R22) applied to the gap-`G` part of `ĉ_{ax}`** (`readout.md:74–79`): from (R18) at the
static loss `ε` (`r18`, `r18hom`), LENGTH and the evaluation on the readout torus,
`σ_G ≤ 2(C₂₂+1) t₀ e^{−b(m−G)+ε'm} d^{−G}` for `G ≤ m`. -/
theorem rd9DSigma_le (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' : ℝ} (ht₀ : 0 < t₀) (_hC₂₂ : 0 ≤ C₂₂)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (a : SchedInterval (t + 1) H) (x : Fin d)
    (G : ℕ) (hG : G ≤ a.len) :
    rd9DSigma 𝓜 ξ w ρ η y a x G ≤
      2 * (C₂₂ + 1) * t₀ * Real.exp (-b * ((a.len : ℝ) - G) + ε' * a.len) * ((d : ℝ) ^ G)⁻¹ := by
  have hpm : 0 < pm ξ a.len := by
    unfold pm
    have := a.len_pos
    have h1 : 0 < 1 - ξ := by linarith
    positivity
  unfold rd9DSigma
  set S0 := ((𝓜.namesOf a).filter (fun nm => 𝓜.nKind nm = NKind.D x)).filter
    (fun nm => (𝓜.nShape nm).2.2 = G) with hS0
  set g : 𝓜.Name → ℕ × ℕ := fun nm => ((𝓜.nShape nm).1, (𝓜.nShape nm).2.1) with hg
  set Sh := S0.image g with hSh
  have hmem : ∀ nm ∈ S0, 𝓜.nIv nm = some a ∧ 𝓜.nKind nm = NKind.D x ∧ (𝓜.nShape nm).2.2 = G := by
    intro nm hnm
    simp only [hS0, Finset.mem_filter, RDModel.namesOf, Finset.mem_univ, true_and] at hnm
    exact ⟨hnm.1.1, hnm.1.2, hnm.2⟩
  -- Step 1: evaluation on the torus
  have h1 : ∑ nm ∈ S0, 2 * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖ ≤
      2 * ∑ nm ∈ S0, t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun nm _ => mul_le_mul_of_nonneg_left
      (rd9D_norm_aeval_le _ _ y hy0 hy3 (hH.r18hom w ρ η nm)) (by norm_num)
  -- Step 2–3: group by the shape `(k, l)` and apply (R18)
  have h2 : ∑ nm ∈ S0, t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) ≤
      ∑ sh ∈ Sh, (K.Cε * t₀) ^ sh.1 * Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) *
        thetaW d ^ sh.2 * ((d : ℝ) ^ G)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Sh)
      (fun nm hnm => Finset.mem_image_of_mem g hnm)]
    refine Finset.sum_le_sum fun sh _ => ?_
    have e : ∀ nm ∈ S0.filter (fun nm => g nm = sh),
        t₀ ^ (𝓜.nShape nm).1 * l1Norm (𝓜.coef w ρ η nm) = t₀ ^ sh.1 * l1Norm (𝓜.coef w ρ η nm) := by
      intro nm hnm
      have hgs := (Finset.mem_filter.1 hnm).2
      rw [← hgs]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have h18 := hH.r18 w ρ η a sh.1 sh.2 G (some x)
    have hsub : ∑ nm ∈ S0.filter (fun nm => g nm = sh), l1Norm (𝓜.coef w ρ η nm) ≤
        K.Cε ^ sh.1 * Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) * thetaW d ^ sh.2 *
          ((d : ℝ) ^ G)⁻¹ := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) h18
      · intro nm hnm
        have hgs := (Finset.mem_filter.1 hnm).2
        obtain ⟨hiv, hk, hG'⟩ := hmem nm (Finset.mem_filter.1 hnm).1
        have hsh : 𝓜.nShape nm = (sh.1, sh.2, G) := by rw [← hgs, ← hG']
        simp only [Finset.mem_filter, RDModel.namesOf, Finset.mem_univ, true_and]
        exact ⟨hiv, hsh, hk⟩
      · intro nm _ _
        unfold l1Norm
        exact Finset.sum_nonneg fun μ _ => norm_nonneg _
    calc t₀ ^ sh.1 * ∑ nm ∈ S0.filter (fun nm => g nm = sh), l1Norm (𝓜.coef w ρ η nm)
        ≤ t₀ ^ sh.1 * (K.Cε ^ sh.1 * Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) * thetaW d ^ sh.2 *
          ((d : ℝ) ^ G)⁻¹) := mul_le_mul_of_nonneg_left hsub (pow_nonneg ht₀.le _)
      _ = _ := by rw [mul_pow]; ring
  -- Step 4: (R22)
  have hcond : ∀ sh ∈ Sh, 1 ≤ sh.1 ∧ a.len ≤ G + sh.2 + K.Clen * sh.1 := by
    intro sh hsh
    obtain ⟨nm, hnm, rfl⟩ := Finset.mem_image.1 hsh
    obtain ⟨hiv, -, hG'⟩ := hmem nm hnm
    have hl := hH.length nm a hiv
    refine ⟨hl.1, ?_⟩
    have := hl.2.2.1
    rw [hG'] at this
    simp only [hg]
    omega
  have h3 := hR22 a.len G a.len_pos hG Sh hcond
  have hfin : (pm ξ a.len)⁻¹ * ∑ nm ∈ S0, 2 * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖ ≤
      2 * ((∑ sh ∈ Sh, (K.Cε * t₀) ^ sh.1 * Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) *
        thetaW d ^ sh.2 * ((d : ℝ) ^ G)⁻¹) / pm ξ a.len) := by
    rw [div_eq_mul_inv]
    calc (pm ξ a.len)⁻¹ * ∑ nm ∈ S0, 2 * ‖MvPolynomial.aeval y (𝓜.coef w ρ η nm)‖
        ≤ (pm ξ a.len)⁻¹ * (2 * ∑ sh ∈ Sh, (K.Cε * t₀) ^ sh.1 *
            Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) * thetaW d ^ sh.2 * ((d : ℝ) ^ G)⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
            (inv_nonneg.2 hpm.le)
      _ = _ := by ring
  refine hfin.trans ?_
  have hE : 0 ≤ t₀ * Real.exp (-b * ((a.len : ℝ) - G) + ε' * a.len) * ((d : ℝ) ^ G)⁻¹ := by
    positivity
  calc 2 * ((∑ sh ∈ Sh, (K.Cε * t₀) ^ sh.1 * Real.exp (ε * ((a.len : ℝ) + sh.2 + G)) *
        thetaW d ^ sh.2 * ((d : ℝ) ^ G)⁻¹) / pm ξ a.len)
      ≤ 2 * (C₂₂ * t₀ * Real.exp (-b * ((a.len : ℝ) - G) + ε' * a.len) * ((d : ℝ) ^ G)⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ _ := by nlinarith

/-- Gaps beyond the interval length carry no names (LENGTH, `G ≤ m`). -/
theorem rd9DSigma_eq_zero (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (y : Fin 6 → ℂ) (a : SchedInterval (t + 1) H)
    (x : Fin d) (G : ℕ) (hG : a.len < G) : rd9DSigma 𝓜 ξ w ρ η y a x G = 0 := by
  unfold rd9DSigma
  rw [Finset.sum_eq_zero, mul_zero]
  intro nm hnm
  simp only [Finset.mem_filter, RDModel.namesOf, Finset.mem_univ, true_and] at hnm
  have hl := hH.length nm a hnm.1.1
  omega


/-- **(R23)** (`readout.md:86–96`: "For any fixed `p ≥ 2`, conditional on the prefix up to arrival,
the hidden data and the schedule, we have `E|ĉ_{ax}|^p ≤ C_p t₀^p`"): averaged over the hit length
of the reverse trial at the processing time, the `p`-th moment of `ĉ_{ax}` is
`≤ 2^{p−1}(2(C₂₂+1)t₀)^p (1 + c^{1−p}/(1−e^{−δ}))`, for every `δ > 0` with
`δ ≤ log d − (p−1)(−log κ) − pε'`. -/
theorem rd9D_cHat_moment (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' : ℝ} (ht₀ : 0 < t₀) (hC₂₂ : 0 ≤ C₂₂) (hε'b : ε' ≤ b)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hδp : δ ≤ Real.log d - (p - 1) * (-Real.log κ) - p * ε')
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (a : SchedInterval (t + 1) H)
    (x : Fin d) (j : ℕ) :
    ∑ r : Fin (H + 1), revHitLaw d H κ c j r *
        ‖MvPolynomial.aeval y (𝓜.cHat ξ w ρ η h (fun _ => r) a x)‖ ^ p ≤
      2 ^ (p - 1) * (2 * (C₂₂ + 1) * t₀) ^ p * (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) := by
  have hp0 : 0 ≤ p := by linarith
  have hpne : p ≠ 0 := by linarith
  set σ := rd9DSigma 𝓜 ξ w ρ η y a x with hσdef
  set A := 2 * (C₂₂ + 1) * t₀ with hAdef
  have hA : 0 < A := by positivity
  have hσ0' : ∀ G, 0 ≤ σ G := rd9DSigma_nonneg 𝓜 hξ0 hξ1 w ρ η y a x
  have hq : ∀ r, 0 < qRev d κ c r := rd9_D_qRev_pos hd hκ hc.1
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc.1
  set e : Fin (H + 1) → ℝ := fun r =>
    if 1 ≤ (r : ℕ) then (qRev d κ c r)⁻¹ * σ r else 0 with he
  have he0 : ∀ r, 0 ≤ e r := fun r => by
    simp only [he]
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 (hq _).le) (hσ0' _)
    · exact le_rfl
  -- `σ_0 ≤ A`
  have hσ0 : σ 0 ≤ A := by
    have h0 := rd9DSigma_le 𝓜 hd hH hξ0 hξ1 ht₀ hC₂₂ hR22 y hy0 hy3 w ρ η a x 0 (Nat.zero_le _)
    have hexp : Real.exp (-b * ((a.len : ℝ) - (0 : ℕ)) + ε' * a.len) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (0 : ℝ) ≤ a.len := Nat.cast_nonneg _
      push_cast
      nlinarith
    calc σ 0 ≤ A * Real.exp (-b * ((a.len : ℝ) - (0 : ℕ)) + ε' * a.len) * ((d : ℝ) ^ 0)⁻¹ := h0
      _ ≤ A * 1 * 1 := by
        rw [pow_zero, inv_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA.le) zero_le_one
      _ = A := by ring
  -- the hit terms
  have hterm : ∀ r : Fin (H + 1), revHitLaw d H κ c j r * e r ^ p ≤
      (c : ℝ) ^ (1 - p) * A ^ p * Real.exp (-((r : ℕ) * δ)) := by
    intro r
    have hR : 0 ≤ (c : ℝ) ^ (1 - p) * A ^ p * Real.exp (-((r : ℕ) * δ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hcR.le _) (Real.rpow_nonneg hA.le _))
        (Real.exp_pos _).le
    by_cases hr1 : 1 ≤ (r : ℕ)
    · by_cases hrl : (r : ℕ) ≤ a.len
      · have hσr := rd9DSigma_le 𝓜 hd hH hξ0 hξ1 ht₀ hC₂₂ hR22 y hy0 hy3 w ρ η a x r hrl
        have her : e r ≤ (qRev d κ c r)⁻¹ *
            (A * Real.exp (-b * ((a.len : ℝ) - (r : ℕ)) + ε' * a.len) * ((d : ℝ) ^ (r : ℕ))⁻¹) := by
          simp only [he, if_pos hr1]
          exact mul_le_mul_of_nonneg_left hσr (inv_nonneg.2 (hq _).le)
        calc revHitLaw d H κ c j r * e r ^ p
            ≤ qRev d κ c r * ((qRev d κ c r)⁻¹ *
              (A * Real.exp (-b * ((a.len : ℝ) - (r : ℕ)) + ε' * a.len) *
                ((d : ℝ) ^ (r : ℕ))⁻¹)) ^ p :=
              mul_le_mul (rd9_D_revHitLaw_le_qRev hd hκ hc.1 j r hr1)
                (Real.rpow_le_rpow (he0 r) her hp0) (Real.rpow_nonneg (he0 r) p) (hq _).le
          _ ≤ _ := rd9D_exp_calc hd hκ hc.1 hp hδp hε'b hA (r : ℕ) a.len hrl
      · have hz : e r = 0 := by
          simp only [he, if_pos hr1]
          rw [hσdef, rd9DSigma_eq_zero 𝓜 hd hH w ρ η y a x r (by omega), mul_zero]
        rw [hz, Real.zero_rpow hpne, mul_zero]
        exact hR
    · have hz : e r = 0 := by simp only [he, if_neg hr1]
      rw [hz, Real.zero_rpow hpne, mul_zero]
      exact hR
  -- pointwise power bound
  have hpow : ∀ r : Fin (H + 1),
      ‖MvPolynomial.aeval y (𝓜.cHat ξ w ρ η h (fun _ => r) a x)‖ ^ p ≤
        2 ^ (p - 1) * (σ 0 ^ p + e r ^ p) := by
    intro r
    have h1 := rd9D_norm_cHat_le 𝓜 hd hκ hc.1 hξ0 hξ1 w ρ η h y r a x
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp0).trans
      (rd9D_add_rpow_le (hσ0' 0) (he0 r) hp)
  have hrhl0 : ∀ r, 0 ≤ revHitLaw d H κ c j r := rd9_D_revHitLaw_nonneg hd hκ hc j
  -- the geometric series
  have hgeom : ∑ r : Fin (H + 1), (c : ℝ) ^ (1 - p) * A ^ p * Real.exp (-((r : ℕ) * δ)) ≤
      (c : ℝ) ^ (1 - p) * A ^ p * (1 / (1 - Real.exp (-δ))) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.rpow_nonneg hcR.le _) (Real.rpow_nonneg hA.le _))
    have e1 : ∀ r : Fin (H + 1), Real.exp (-((r : ℕ) * δ)) = Real.exp (-δ) ^ (r : ℕ) := by
      intro r
      rw [← Real.exp_nat_mul]
      ring_nf
    simp_rw [e1]
    rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-δ) ^ i) (H + 1)]
    exact geom_sum_le_inv_one_sub (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) _
  calc ∑ r : Fin (H + 1), revHitLaw d H κ c j r *
        ‖MvPolynomial.aeval y (𝓜.cHat ξ w ρ η h (fun _ => r) a x)‖ ^ p
      ≤ ∑ r : Fin (H + 1), revHitLaw d H κ c j r * (2 ^ (p - 1) * (σ 0 ^ p + e r ^ p)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpow r) (hrhl0 r)
    _ = 2 ^ (p - 1) * (σ 0 ^ p * ∑ r : Fin (H + 1), revHitLaw d H κ c j r +
          ∑ r : Fin (H + 1), revHitLaw d H κ c j r * e r ^ p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ ≤ 2 ^ (p - 1) * (A ^ p * 1 + (c : ℝ) ^ (1 - p) * A ^ p * (1 / (1 - Real.exp (-δ)))) := by
        rw [rd9_D_revHitLaw_sum]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ((Finset.sum_le_sum fun r _ => hterm r).trans
          hgeom)) (by positivity)
        rw [mul_one, mul_one]
        exact Real.rpow_le_rpow (hσ0' 0) hσ0 hp0
    _ = _ := by ring


/-- The per-step `p`-th moment of `ĉ` summed over the (at most one) interval processed at `j`. -/
theorem rd9D_step_cHat_moment (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' : ℝ} (ht₀ : 0 < t₀) (hC₂₂ : 0 ≤ C₂₂) (hε'b : ε' ≤ b)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hδp : δ ≤ Real.log d - (p - 1) * (-Real.log κ) - p * ε')
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (j : Fin t) (ω : Fin t → RD9Alph d m H) (x : Fin d) :
    ∑ r : Fin (H + 1), revHitLaw d H κ c j r *
        ‖∑ a ∈ rd9DSet h.1 (Fin.castSucc j),
          MvPolynomial.aeval y (𝓜.cHat ξ (rd9DW ω) (rd9DRho ω) η h (fun _ => r) a x)‖ ^ p ≤
      2 ^ (p - 1) * (2 * (C₂₂ + 1) * t₀) ^ p * (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (rd9DSet_card h.1 (Fin.castSucc j)) with h0 | h1
  · rw [Finset.card_eq_zero.1 h0]
    simp only [Finset.sum_empty, norm_zero]
    rw [Real.zero_rpow (by linarith)]
    simp only [mul_zero, Finset.sum_const_zero]
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc.1
    have h1e : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 ≤ (1 - Real.exp (-δ)) := by linarith
    have hA : 0 ≤ 2 * (C₂₂ + 1) * t₀ := by positivity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hA _))
      (add_nonneg zero_le_one (div_nonneg (Real.rpow_nonneg hcR.le _) this))
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha]
    simp only [Finset.sum_singleton]
    exact rd9D_cHat_moment 𝓜 hd hH hκ hc hξ0 hξ1 ht₀ hC₂₂ hε'b hR22 y hy0 hy3 hp hδ hδp
      (rd9DW ω) (rd9DRho ω) η h a x j

end Moments

section Compensator

variable {d m H : ℕ}

/-- The experiment kernel's marginal on the hit length. -/
theorem rd9DKer_marg (Qd : Quadrature d m) (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {t : ℕ} (j : Fin t)
    (ω : Fin t → RD9Alph d m H) (f : Fin (H + 1) → ℝ) :
    ∑ a : RD9Alph d m H, (rd9DKer Qd hd H hκ hc t).κ j ω a * f a.2.2 =
      ∑ r, revHitLaw d H κ c j r * f r := by
  simp only [rd9DKer]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have e : ∀ (ℓ : Letter d) (l : Fin m), ∑ r : Fin (H + 1),
      genLaw Qd ℓ l * revHitLaw d H κ c j r * f r =
      genLaw Qd ℓ l * ∑ r, revHitLaw d H κ c j r * f r := by
    intro ℓ l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp_rw [e, ← Finset.sum_mul]
  have hsum : ∑ π : Equiv.Perm (Fin d), ∑ i : Fin d, ∑ l : Fin m, genLaw Qd (π, i) l = 1 := by
    rw [← rd9_D_sum_genLaw Qd (by omega), Fintype.sum_prod_type]
  rw [hsum, one_mul]

/-- `‖1 − d 1{x' = x}‖ ≤ d`. -/
theorem rd9D_norm_coef_le (hd : 1 ≤ d) (x' x : Fin d) :
    ‖1 - (d : ℂ) * (if x' = x then 1 else 0)‖ ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  split_ifs
  · rw [mul_one, show (1 : ℂ) - (d : ℂ) = (((1 : ℝ) - d : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [mul_zero, sub_zero, norm_one]
    exact hd1

/-- **The increment's moments in terms of `R⁰_j = ∑_x |B_{jx}|²`** (`readout.md:100–102`, "Its
conditional `p` and second moments sum to at most `C_p t₀² R_j⁰`"): pointwise
`‖∑_x (1 − d 1{x' = x}) B_x ĉ_x‖^p ≤ d^{p−1} d^p B_max^{p−2} ∑_x |B_x|² |ĉ_x|^p`. -/
theorem rd9D_Z_pow_le (hd : 1 ≤ d) {p Bmax : ℝ} (hp : 2 ≤ p) (Bv cv : Fin d → ℂ)
    (hB : ∀ x, ‖Bv x‖ ≤ Bmax) (x' : Fin d) :
    ‖∑ x, (1 - (d : ℂ) * (if x' = x then 1 else 0)) * (Bv x * cv x)‖ ^ p ≤
      (d : ℝ) ^ (p - 1) * (d : ℝ) ^ p * Bmax ^ (p - 2) * ∑ x, ‖Bv x‖ ^ 2 * ‖cv x‖ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ‖∑ x, (1 - (d : ℂ) * (if x' = x then 1 else 0)) * (Bv x * cv x)‖ ≤
      ∑ x, (d : ℝ) * (‖Bv x‖ * ‖cv x‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (rd9D_norm_coef_le hd x' x) (by positivity)
  have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hp0
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin d)))
    (f := fun x => (d : ℝ) * (‖Bv x‖ * ‖cv x‖)) (by linarith : (1 : ℝ) ≤ p)
    (fun x _ => by positivity)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  refine h2.trans (h3.trans ?_)
  rw [mul_assoc ((d : ℝ) ^ (p - 1)), mul_assoc ((d : ℝ) ^ (p - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd0 _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hBp : ‖Bv x‖ ^ p ≤ Bmax ^ (p - 2) * ‖Bv x‖ ^ 2 := by
    rw [show p = (p - 2) + 2 by ring, Real.rpow_add' (norm_nonneg _) (by linarith),
      Real.rpow_two, show (p - 2) + 2 - 2 = p - 2 by ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith))
      (by positivity)
  rw [Real.mul_rpow hd0 (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  calc (d : ℝ) ^ p * (‖Bv x‖ ^ p * ‖cv x‖ ^ p)
      ≤ (d : ℝ) ^ p * (Bmax ^ (p - 2) * ‖Bv x‖ ^ 2 * ‖cv x‖ ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBp (Real.rpow_nonneg
          (norm_nonneg _) _)) (Real.rpow_nonneg hd0 _)
    _ = _ := by ring

end Compensator

section CompensatorModel

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel P Qd t H Qlen r₁ κ c B}
  {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- The constant of the per-step moment bound: `D_p M_p` with `D_p = d^{p−1} d^p B_max^{p−2}` and
`M_p = 2^{p−1}(2(C₂₂+1))^p (1 + c^{1−p}/(1−e^{−δ}))`. -/
noncomputable def rd9DConst (d : ℕ) (c : ℚ) (Bmax C₂₂ p δ : ℝ) : ℝ :=
  (d : ℝ) ^ (p - 1) * (d : ℝ) ^ p * Bmax ^ (p - 2) *
    (2 ^ (p - 1) * (2 * (C₂₂ + 1)) ^ p * (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))))

theorem rd9DConst_nonneg (d : ℕ) {c : ℚ} (hc0 : 0 < c) {Bmax C₂₂ p δ : ℝ} (hB : 0 ≤ Bmax)
    (hC₂₂ : 0 ≤ C₂₂) (hδ : 0 < δ) : 0 ≤ rd9DConst d c Bmax C₂₂ p δ := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have h1e : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 ≤ (1 - Real.exp (-δ)) := by linarith
  unfold rd9DConst
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hB _))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      (add_nonneg zero_le_one (div_nonneg (Real.rpow_nonneg hcR.le _) this)))

/-- **The conditional `p`-th moment of `w_j` is at most `C t₀² R⁰_j`** (`readout.md:102`). -/
theorem rd9D_ker_moment (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hC₂₂ : 0 ≤ C₂₂)
    (hε'b : ε' ≤ b)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hδp : δ ≤ Real.log d - (p - 1) * (-Real.log κ) - p * ε')
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) (j : Fin t) (ω : Fin t → RD9Alph d m H) :
    ∑ a, (rd9DKer Qd hd H hκ hc t).κ j ω a * ‖rd9DZ (rd9DBeta 𝓜 ξ η h y) j ω a‖ ^ p ≤
      rd9DConst d c K.Bmax C₂₂ p δ * t₀ ^ 2 * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by
  have hp0 : 0 ≤ p := by linarith
  set cs : Fin (H + 1) → Fin d → ℂ := fun r x => ∑ a ∈ rd9DSet h.1 (Fin.castSucc j),
    MvPolynomial.aeval y (𝓜.cHat ξ (rd9DW ω) (rd9DRho ω) η h (fun _ => r) a x) with hcs
  set Dc := (d : ℝ) ^ (p - 1) * (d : ℝ) ^ p * K.Bmax ^ (p - 2) with hDc
  have hDc0 : 0 ≤ Dc := by
    have hB := hH.bslBd (rd9DW ω) 0 ⟨0, by omega⟩
    have hB0 : 0 ≤ K.Bmax := (norm_nonneg _).trans hB
    positivity
  set Mt := 2 ^ (p - 1) * (2 * (C₂₂ + 1) * t₀) ^ p *
    (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) with hMt
  have hpt : ∀ a : RD9Alph d m H, ‖rd9DZ (rd9DBeta 𝓜 ξ η h y) j ω a‖ ^ p ≤
      Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 * ‖cs a.2.2 x‖ ^ p := by
    intro a
    exact rd9D_Z_pow_le (by omega) hp (fun x => 𝓜.Bsl (rd9DW ω) j x) (cs a.2.2)
      (fun x => hH.bslBd _ _ _) (a.1.1 a.1.2)
  have hk0 := (rd9DKer Qd hd H hκ hc t).nonneg j ω
  calc ∑ a, (rd9DKer Qd hd H hκ hc t).κ j ω a * ‖rd9DZ (rd9DBeta 𝓜 ξ η h y) j ω a‖ ^ p
      ≤ ∑ a, (rd9DKer Qd hd H hκ hc t).κ j ω a *
          (Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 * ‖cs a.2.2 x‖ ^ p) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hk0 a)
    _ = ∑ r, revHitLaw d H κ c j r * (Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 * ‖cs r x‖ ^ p) :=
        rd9DKer_marg Qd hd hκ hc j ω
          (fun r => Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 * ‖cs r x‖ ^ p)
    _ = Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 *
          ∑ r, revHitLaw d H κ c j r * ‖cs r x‖ ^ p := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
        ring
    _ ≤ Dc * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 * Mt := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) hDc0
        exact rd9D_step_cHat_moment 𝓜 hd hH hκ hc hξ0 hξ1 ht₀ hC₂₂ hε'b hR22 y hy0 hy3
          (by linarith) hδ hδp η h j ω x
    _ ≤ rd9DConst d c K.Bmax C₂₂ p δ * t₀ ^ 2 * ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by
        have hcR : (0 : ℝ) < c := by exact_mod_cast hc.1
        have h1e : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        have hX : 0 ≤ 2 ^ (p - 1) * (2 * (C₂₂ + 1)) ^ p *
            (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by positivity) _))
            (add_nonneg zero_le_one (div_nonneg (Real.rpow_nonneg hcR.le _) (by linarith)))
        have htp : t₀ ^ p ≤ t₀ ^ 2 := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_ge ht₀ ht₀1 hp
        have hMt' : Mt ≤ 2 ^ (p - 1) * (2 * (C₂₂ + 1)) ^ p *
            (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) * t₀ ^ 2 := by
          rw [hMt, Real.mul_rpow (by positivity) ht₀.le]
          calc 2 ^ (p - 1) * ((2 * (C₂₂ + 1)) ^ p * t₀ ^ p) *
                (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ)))
              = 2 ^ (p - 1) * (2 * (C₂₂ + 1)) ^ p *
                (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) * t₀ ^ p := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left htp hX
        rw [← Finset.sum_mul]
        have hR0 : 0 ≤ ∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by positivity
        calc Dc * ((∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) * Mt)
            ≤ Dc * ((∑ x, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) * (2 ^ (p - 1) * (2 * (C₂₂ + 1)) ^ p *
              (1 + (c : ℝ) ^ (1 - p) / (1 - Real.exp (-δ))) * t₀ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMt' hR0) hDc0
          _ = _ := by unfold rd9DConst; rw [hDc]; ring

end CompensatorModel

section Assembly

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel P Qd t H Qlen r₁ κ c B}
  {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- The hit-length laws of all times form a probability law on the hit vectors. -/
theorem rd9D_sum_prod_revHitLaw (d H : ℕ) (κ c : ℚ) (t : ℕ) :
    ∑ hits : Fin (t + 1) → Fin (H + 1), ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) = 1 := by
  rw [← Fintype.prod_sum (fun (τ : Fin (t + 1)) (b : Fin (H + 1)) => revHitLaw d H κ c τ b)]
  exact Finset.prod_eq_one fun τ _ => rd9_D_revHitLaw_sum _

/-- **The readout hidden data have a probability law** (`readout.md:11`, the schedule draws;
`packets.md:46`, the `W`-law; uniform name phases of order `m ≥ 2`; the other hidden laws, `oth`). -/
theorem rd9D_hLaw (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) :
    (∀ h : 𝓜.Hd, 0 ≤ 𝓜.hLaw ξ h) ∧ ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h = 1 := by
  have hL := hH.rd4 w ρ η
  have hWp0 : ∀ k, 0 ≤ 𝓜.Wp k := hL.Wp_nonneg
  have hWp1 : ∑ k, 𝓜.Wp k = 1 := hL.Wp_sum
  have hm2 : 2 ≤ 𝓜.mξ := hL.m_ge
  obtain ⟨hoth0, hoth1⟩ := hH.oth
  have hdl0 : ∀ x : Draw H, 0 ≤ drawLaw ξ H x := drawLaw_nonneg hξ0.le hξ1.le H
  have hmR : (0 : ℝ) < 𝓜.mξ := by exact_mod_cast (show 0 < 𝓜.mξ by omega)
  refine ⟨fun h => ?_, ?_⟩
  · unfold RDModel.hLaw
    refine mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun τ _ => hdl0 _)
      (Finset.prod_nonneg fun τ _ => hWp0 _)) (by positivity)) (hoth0 _)
  · unfold RDModel.hLaw
    simp only [RDModel.Hd, RHidT, Fintype.sum_prod_type]
    have e1 : ∀ (sc : Fin (t + 1) → Draw H) (W : Fin (t + 1) → Fin 𝓜.WK), ∑ o : 𝓜.Oth, (∏ τ, drawLaw ξ H (sc τ)) *
          (∏ τ, 𝓜.Wp (W τ)) * ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw o =
        (∏ τ, drawLaw ξ H (sc τ)) * (∏ τ, 𝓜.Wp (W τ)) * ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) := by
      intro sc W
      rw [← Finset.mul_sum, hoth1, mul_one]
    simp_rw [e1]
    have e2 : ∀ (sc : Fin (t + 1) → Draw H) (W : Fin (t + 1) → Fin 𝓜.WK),
        ∑ ph : 𝓜.Name → Fin 𝓜.mξ, (∏ τ, drawLaw ξ H (sc τ)) * (∏ τ, 𝓜.Wp (W τ)) *
          ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) = (∏ τ, drawLaw ξ H (sc τ)) * (∏ τ, 𝓜.Wp (W τ)) := by
      intro sc W
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpow : (𝓜.mξ : ℝ) ^ Fintype.card 𝓜.Name * ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hmR.ne', one_pow]
      linear_combination ((∏ τ, drawLaw ξ H (sc τ)) * ∏ τ, 𝓜.Wp (W τ)) * hpow
    simp_rw [e2]
    rw [← Finset.sum_mul_sum]
    rw [← Fintype.prod_sum (fun (τ : Fin (t + 1)) (x : Draw H) => drawLaw ξ H x),
      ← Fintype.prod_sum (fun (τ : Fin (t + 1)) (k : Fin 𝓜.WK) => 𝓜.Wp k)]
    rw [Finset.prod_eq_one fun τ _ => drawLaw_sum_eq_one ξ H,
      Finset.prod_eq_one fun τ _ => hWp1, one_mul]

/-- `bareRev` as a mixture over the readout hidden data of bare sums. -/
theorem rd9D_bareRev_eq (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (n : ℕ) (T : ℝ)
    (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ) :
    𝓜.bareRev ξ n T F = ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
      ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          (rd9DVb P n T w * F w ρ h hits) := by
  unfold RDModel.bareRev
  rw [rd9D_bareE_eq]
  simp_rw [Finset.mul_sum]
  calc _ = ∑ w : Word d t, ∑ h : 𝓜.Hd, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        rd9DVb P n T w * mass d t * postW Qd w ρ *
          (𝓜.hLaw ξ h * ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) * F w ρ h hits)) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun hits _ => ?_
      ring

end Assembly

section Assembly2

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel P Qd t H Qlen r₁ κ c B}
  {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **RD9 at fixed readout hidden data `h`** (`readout.md:100–104`): the bare `2a_H`-moment of `D`
is at most the square root of the (B26) bound, once `C₀ t₀² ≤ c₂₆`. -/
theorem rd9D_h_bound
    (H_mart_holder : ∀ {α : Type} [Fintype α] {n : ℕ} (K : SeqKer α n)
      (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    (hd : 2 ≤ d) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' aH δ2 δq C : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1)
    (hC₂₂ : 0 ≤ C₂₂) (hε'b : ε' ≤ b)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    (haH : 1 ≤ aH)
    (hC : ∀ z : ℂ, ‖1 + z‖ ^ (4 * aH) ≤
      1 + (4 * aH) * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ (4 * aH)))
    (hC0 : 0 ≤ C) (hδ2 : 0 < δ2) (hδ2p : δ2 ≤ Real.log d - (2 - 1) * (-Real.log κ) - 2 * ε')
    (hδq : 0 < δq) (hδqp : δq ≤ Real.log d - (4 * aH - 1) * (-Real.log κ) - (4 * aH) * ε')
    (hsmall : C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ (4 * aH) δq) *
      t₀ ^ 2 ≤ K.c26)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) :
    ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
      Real.sqrt (K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)) := by
  set q := 4 * aH with hqdef
  have hq2 : 2 ≤ q := by rw [hqdef]; linarith
  set Kr := rd9DKer Qd hd H hκ hc t with hKr
  set β := rd9DBeta 𝓜 ξ η h y with hβ
  set Vf : (Fin t → RD9Alph d m H) → ℝ := fun ω => rd9DVb P n T (rd9DW ω) with hVf
  set Rw : Word d t → ℝ := fun w => ∑ j ∈ Finset.range (t + 1), ∑ x : Fin d, ‖𝓜.Bsl w j x‖ ^ 2
    with hRw
  have hVf0 : ∀ ω, 0 ≤ Vf ω := fun ω => rd9DVb_nonneg P n T _
  have hlaw0 : ∀ ω, 0 ≤ Kr.law ω := fun ω => Kr.law_nonneg ω
  -- Step 1: transfer to the experiment
  have hPi : ∀ (ω : Fin t → RD9Alph d m H) (b' : Fin (H + 1)),
      ‖MvPolynomial.aeval y (𝓜.Db ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b'))‖ ^ (2 * aH) =
        ∏ j, (‖1 + rd9DZ β j ω (ω j)‖ ^ q) ^ (1 / (2 : ℝ)) := by
    intro ω b'
    rw [rd9D_Db_eq hd hH η h y ω b', norm_prod,
      ← Real.finsetProd_rpow _ _ (fun j _ => norm_nonneg _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_mul (norm_nonneg _), hqdef]
    congr 1
    ring
  have hstep1 : ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) =
      ∑ ω, Kr.law ω * (Vf ω * ∏ j, (‖1 + rd9DZ β j ω (ω j)‖ ^ q) ^ (1 / (2 : ℝ))) := by
    rw [rd9D_transfer Qd hd hκ hc (fun w ρ hits =>
      rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hPi]
    rw [← Finset.sum_mul, ← Finset.mul_sum, rd9_D_revHitLaw_sum, mul_one]
  -- Step 2: the compensator is dominated by `c₂₆ ∑_j R⁰_j`
  have hA : ∀ ω, ∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) ≤ K.c26 * Rw (rd9DW ω) := by
    intro ω
    have hj : ∀ j : Fin t, C * ∑ a, Kr.κ j ω a *
        (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) ≤
        K.c26 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by
      intro j
      have h2 := rd9D_ker_moment hd hH hκ hc hξ0 hξ1 ht₀ ht₀1 hC₂₂ hε'b hR22 y hy0 hy3
        (p := 2) le_rfl hδ2 hδ2p η h j ω
      have hqm := rd9D_ker_moment hd hH hκ hc hξ0 hξ1 ht₀ ht₀1 hC₂₂ hε'b hR22 y hy0 hy3
        (p := q) hq2 hδq hδqp η h j ω
      have hR0 : 0 ≤ ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by positivity
      have hsplit : ∑ a, Kr.κ j ω a * (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) =
          ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => mul_add _ _ _
      rw [hsplit]
      calc C * (∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ (2 : ℝ) +
            ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ q)
          ≤ C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 * t₀ ^ 2 *
              ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 +
            rd9DConst d c K.Bmax C₂₂ q δq * t₀ ^ 2 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 hqm) hC0
        _ = C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ q δq) * t₀ ^ 2 *
              ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by ring
        _ ≤ K.c26 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsmall hR0
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.mul_sum]
    have hc26 : 0 ≤ K.c26 := by
      have := hsmall
      have h0 : 0 ≤ C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ q δq) * t₀ ^ 2 := by
        have hB0 : 0 ≤ K.Bmax := (norm_nonneg _).trans (hH.bslBd (rd9DW ω) 0 ⟨0, by omega⟩)
        have := rd9DConst_nonneg d hc.1 (Bmax := K.Bmax) (C₂₂ := C₂₂) (p := 2) hB0 hC₂₂ hδ2
        have := rd9DConst_nonneg d hc.1 (Bmax := K.Bmax) (C₂₂ := C₂₂) (p := q) hB0 hC₂₂ hδq
        positivity
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hc26
    rw [hRw]
    simp only
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ t))
      (fun j _ _ => by positivity)
  -- Step 3: MART-H at `r = 2`
  have hmart := rd9D_mart_apply H_mart_holder Qd hd hκ hc β
    (fun j ω ω' hω => rd9DBeta_past hd hH η h y j ω ω' hω) hC Vf hVf0
  -- Step 4: back to the bare law and (B26)
  have hback : ∑ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) =
      bareE P Qd n T t (fun w _ => Real.exp (K.c26 * Rw w)) := by
    rw [rd9D_bareE_eq]
    have e1 : ∀ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) =
        ∑ b' : Fin (H + 1), Kr.law ω * revHitLaw d H κ c t b' *
          (rd9DVb P n T (rd9DW ω) * Real.exp (K.c26 * Rw (rd9DW ω))) := by
      intro ω
      rw [← Finset.sum_mul, ← Finset.mul_sum, rd9_D_revHitLaw_sum, mul_one]
    simp_rw [e1]
    rw [← rd9D_transfer Qd hd hκ hc (fun w _ _ => rd9DVb P n T w * Real.exp (K.c26 * Rw w))]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, rd9D_sum_prod_revHitLaw, mul_one]
    ring
  have hinner : ∑ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) ≤
      K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T) := by
    have hpt : ∀ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
        (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) ≤
        Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hlaw0 ω)
      have hV2 : Vf ω ^ (2 : ℝ) ≤ Vf ω := by
        rw [Real.rpow_two]
        have h1 := rd9DVb_le_one P n T (rd9DW ω)
        nlinarith [hVf0 ω]
      exact mul_le_mul hV2 (Real.exp_le_exp.2 (hA ω)) (Real.exp_pos _).le (hVf0 ω)
    calc _ ≤ ∑ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = bareE P Qd n T t (fun w _ => Real.exp (K.c26 * Rw w)) := hback
      _ ≤ _ := hH.b26
  have hX0 : 0 ≤ ∑ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hlaw0 ω)
      (mul_nonneg (Real.rpow_nonneg (hVf0 ω) _) (Real.exp_pos _).le)
  rw [hstep1, Real.sqrt_eq_rpow]
  exact hmart.trans (Real.rpow_le_rpow hX0 hinner (by norm_num))

end Assembly2

theorem rd9_D
    (H_r22_sum : ∀ {d : ℕ}, 2 ≤ d → ∀ {θ b ε' : ℝ}, 0 < θ → θ < 1 → 0 < b →
      b < -Real.log θ → 0 < ε' →
      ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
        ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
          ∃ C₂₂ t₂₂ : ℝ, 0 ≤ C₂₂ ∧ 0 < t₂₂ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₂ →
            ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm →
            ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + Clen * x.1) →
              (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
                ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
                C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (H_mart_holder : ∀ {α : Type} [Fintype α] {n : ℕ} (K : SeqKer α n)
      (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    {d : ℕ} (hd : 2 ≤ d) {aH b ε' : ℝ} {κ c : ℚ}
    (haH : 2 ≤ aH) (hb : 0 < b) (hbθ : b < -Real.log (thetaW d)) (hε' : 0 < ε') (hε'b : ε' < b)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hq : (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀D : ℝ, 0 < t₀D ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.sqrt (K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)) := by
  have hθ0 : 0 < thetaW d := thetaW_pos hd
  have hθ1 : thetaW d < 1 := by
    have h1 := thetaW_lt hd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 1 / ((d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  obtain ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, hR⟩ := H_r22_sum hd hθ0 hθ1 hb hbθ hε'
  refine ⟨ε₀, hε₀, fun K hK ε hε hεε₀ => ⟨ξ₀, hξ₀, fun ξ hξ hξξ₀ => ?_⟩⟩
  obtain ⟨-, -, -, -, -, hBmax, hrad, -, hCε, -, hc26, -, -⟩ := hK
  obtain ⟨C₂₂, t₂₂, hC₂₂, ht₂₂, hR22⟩ := hR ε ξ K.Cε hε hεε₀ hξ hξξ₀ hCε K.Clen
  obtain ⟨C, hC0, hC⟩ := one_add_rpow_le (4 * aH) (by linarith)
  have hlogκ : Real.log κ < 0 :=
    Real.log_neg (by exact_mod_cast hκ.1) (by exact_mod_cast hκ.2)
  set δ2 := Real.log d - (2 - 1) * (-Real.log κ) - 2 * ε' with hδ2def
  set δq := Real.log d - (4 * aH - 1) * (-Real.log κ) - (4 * aH) * ε' with hδqdef
  have hδq : 0 < δq := by rw [hδqdef]; linarith
  have hδ2 : 0 < δ2 := by
    rw [hδ2def]
    have h1 : (2 - 1) * (-Real.log κ) ≤ (4 * aH - 1) * (-Real.log κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 2 * ε' ≤ 4 * aH * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'.le
    linarith
  set C₀ := C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ (4 * aH) δq) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg hC0 (add_nonneg (rd9DConst_nonneg d hc.1 hBmax hC₂₂ hδ2)
    (rd9DConst_nonneg d hc.1 hBmax hC₂₂ hδq))
  refine ⟨min t₂₂ (min 1 (K.c26 / (C₀ + 1))),
    lt_min ht₂₂ (lt_min one_pos (div_pos hc26 (by linarith))), fun t₀ ht₀ ht₀D => ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ B 𝓜 Ccap hH η y hy
  have ht₀2 : t₀ ≤ t₂₂ := ht₀D.trans (min_le_left _ _)
  have ht₀1 : t₀ ≤ 1 := ht₀D.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₀c : t₀ ≤ K.c26 / (C₀ + 1) := ht₀D.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : C₀ * t₀ ^ 2 ≤ K.c26 := by
    have h1 : t₀ ^ 2 ≤ t₀ := by nlinarith
    have h2 : (C₀ + 1) * t₀ ≤ K.c26 := by
      rw [le_div_iff₀ (by linarith)] at ht₀c
      linarith
    nlinarith
  obtain ⟨hy0, hy3, -, -⟩ := hy
  have hy3' : ‖y 3‖ ≤ 1 := by rw [hy3]; exact (hrad B).2.2.1
  have hξ1 : ξ < 1 := lt_of_le_of_lt hξξ₀ hξ₀1
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    have := Qd.exact 0 (Nat.zero_le _)
    simp at this
  have hhl := rd9D_hLaw hd hH hξ hξ1 (fun _ => (1, ⟨0, by omega⟩)) (fun _ => ⟨0, hm⟩) η
  rw [rd9D_bareRev_eq]
  calc ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ w : Word d t, ∑ ρ : Fin t → Fin m,
        ∑ hits : Fin (t + 1) → Fin (H + 1),
          mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
            (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH))
      ≤ ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          Real.sqrt (K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (rd9D_h_bound H_mart_holder hd hH hκ hc hξ hξ1 ht₀ ht₀1 hC₂₂ hε'b.le
            (hR22 t₀ ht₀ ht₀2) y hy0 hy3' (by linarith) hC hC0 hδ2 hδ2def.le hδq hδqdef.le
            hsmall η h) (hhl.1 h)
    _ = _ := by rw [← Finset.sum_mul, hhl.2, one_mul]

/-- **RD9** under the name requested by the round-1 prover task (`rd9_D_proof`): the same
statement as `N.rd9_D` (frozen statement `AHRDNodes.lean:233` preceded by `H_r22_sum` and
`H_mart_holder`). -/
theorem rd9_D_proof
    (H_r22_sum : ∀ {d : ℕ}, 2 ≤ d → ∀ {θ b ε' : ℝ}, 0 < θ → θ < 1 → 0 < b →
      b < -Real.log θ → 0 < ε' →
      ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
        ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
          ∃ C₂₂ t₂₂ : ℝ, 0 ≤ C₂₂ ∧ 0 < t₂₂ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₂ →
            ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm →
            ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + Clen * x.1) →
              (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
                ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
                C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (H_mart_holder : ∀ {α : Type} [Fintype α] {n : ℕ} (K : SeqKer α n)
      (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    {d : ℕ} (hd : 2 ≤ d) {aH b ε' : ℝ} {κ c : ℚ}
    (haH : 2 ≤ aH) (hb : 0 < b) (hbθ : b < -Real.log (thetaW d)) (hε' : 0 < ε') (hε'b : ε' < b)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hq : (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀D : ℝ, 0 < t₀D ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.sqrt (K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)) :=
  rd9_D H_r22_sum H_mart_holder hd haH hb hbθ hε' hε'b hκ hc hq

end CritFPTAS.AH.N
