import CritFPTAS.ahm2bDefs

/-!
# ahm2b node `rd_transport` (TRANSPORT): the masked live table expectation is at most the bare one

Frozen statement: `AHRDNodes.lean:283` (`CritFPTAS.AH.rd_transport`, v1: extra parameter `ε` in
`RDHyps`); design report `formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4 (hint TRANSPORT),
prover log §11.8.

`may_assume`: **`revLab_law`** (REVLAB, `AHRDNodes.lean:260`), taken here as the explicit hypothesis
`H_revLab_law`, written as the frozen statement verbatim (all its binders universally quantified; it
mentions only sorry-free definitions of `AHRDLabel`/`AHReadTable`/`AHHit`), except that the five
proof binders unused in the type are renamed `_hd, _hκ, _hc, _hB, _hw` (unused-variable linter; the
type is alpha-equivalent, checked by `Expr.eqv` in `scratch/ahm2b/RdTransportCheck.lean`, so
`N.rd_transport : revLab_law → rd_transport` exactly).  It is discharged in `ahm2bFinal.lean` by the
assembled `revLab_law`: `rd_transport := N.rd_transport revLab_law`.  `N.rd_transport_proof` is the
same theorem under the name of the round-1 workflow task.

Source (`proof/readout.md:64, 68`): "Use the priority law before erasure-order survival, keeping
simplicity of the bare path. The hidden priority table conditional on each raw letter recovers exactly
this law on averaging the raw orders"; `pivots.md:140–144`; W-L §4.1: "the second inequality holds
because live histories are bare simple histories with the same mass".

## Proof

Termwise in the history `w`:

* **live `w`** (equality): `liveMass = mass` (`liveMass`); `maskV = maskBare` (`rd_transport_maskV_eq`:
  the rounded cost of `maskV` sums the vertex costs of the *live* departed pivots, which are the bare
  pivots `pivAt` on a live history, `live_bare`, `bareAt_last`, `pivAt_castSucc`); the `(D, x)`-sum of
  the joint draws and request labels, with a test function of the hit lengths only, is the
  `revHitLaw`-average (`H_revLab_law` at the test function `fun hits _ => F … hits`, and the request
  labels sum out by `reqLabLaw_sum`); the hidden priority table average is the posterior average
  `postW` (`AHHidden.prior_table_average`, live `w`);
* **dead `w`**: `liveMass = 0`, and the bare term is `≥ 0` (`hF`; `hLaw ≥ 0` from `drawLaw_nonneg`,
  the `W`-law of `rd4` (`PlacementLawsCore.Wp_nonneg`, at any `η` — `ΦHid` is nonempty, `μΦ` being a
  probability measure) and `oth`; `revHitLaw ≥ 0` from the (R17) mass condition `hc`,
  `rd_transport_revHitLaw_nonneg`).

This is the pattern of `AHAug.augLiveSum_le_augBareSum` (live ⊆ bare simple with the same mass).

Reused: `CritFPTAS.AH.prior_table_average`, `CritFPTAS.AH.live_tail` (AHHidden);
`CritFPTAS.DirectedProblem.live_bare` (ScaleLocal); `CritFPTAS.AH.pivAt_castSucc`, `bareAt_last`
(AHPivotData); `CritFPTAS.AH.postW_nonneg` (AHAug); `CritFPTAS.AH.liveMass` (AHAssembly);
`CritFPTAS.AH.drawLaw_nonneg` (AHSchedule); `CritFPTAS.AH.sum_Icc_pow_mul_one_sub` (AHRevTable);
`CritFPTAS.AH.reqLabLaw_sum` (AHReqTable); Mathlib `Fintype.prod_sum`, `Fin.sum_univ_castSucc`,
`Complex.ofReal_injective`, `Complex.ofReal_sum`, `MeasureTheory.nonempty_of_isProbabilityMeasure`.
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

/-! ## Helpers -/

/-- The (R17) path mass `q_b` is nonnegative. -/
theorem rd_transport_qRev_nonneg {d : ℕ} {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (b : ℕ) : 0 ≤ qRev d κ c b := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  unfold qRev
  positivity

/-- Under the (R17) mass condition the path masses `q_b`, `1 ≤ b ≤ N`, sum to at most one
(`∑_{b ≥ 1} c (κ/d)^b = cκ/(d − κ) ≤ 1`). -/
theorem rd_transport_sum_qRev_le {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, qRev d κ c b ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hκ1 : (κ : ℝ) < 1 := by exact_mod_cast hκ.2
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

/-- The hit-length law `revHitLaw` is nonnegative under the (R17) mass condition. -/
theorem rd_transport_revHitLaw_nonneg {d H : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (τ : ℕ) (b : Fin (H + 1)) :
    0 ≤ revHitLaw d H κ c τ b := by
  unfold revHitLaw
  split_ifs
  · linarith [rd_transport_sum_qRev_le hd hκ hc (min τ H)]
  · exact rd_transport_qRev_nonneg hκ hc _
  · exact le_rfl

/-- On a live history the rounded cost of `maskV` (summed over the live departed pivots) is the
rounded cost of `maskBare` (summed over the bare pivots `pivAt`). -/
theorem rd_transport_maskSum_live {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (n : ℕ) :
    ∀ (t : ℕ) (w : Word d t), P.live w →
      maskSum P (vertexCost P) n t w =
        ∑ k : Fin t, ⌈((n : ℝ) + 1) * vertexCost P (pivAt P w k)⌉₊
  | 0, w, _ => by simp [maskSum, DirectedProblem.liveSumN]
  | t + 1, w, hw => by
    have hw' : P.live (Fin.tail w) := CritFPTAS.AH.live_tail P hw
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw'
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    rw [Fin.sum_univ_castSucc]
    simp_rw [pivAt_castSucc P w]
    rw [← rd_transport_maskSum_live P n t (Fin.tail w) hw']
    have hpl : pivAt P w (Fin.last t) = st.cur := by
      unfold pivAt
      rw [bareAt_last, hbs]
      exact hcur
    rw [hpl]
    show P.liveSumN (maskInc P (vertexCost P) n) t (Fin.tail w) +
        (if (P.run (Fin.tail w)).isSome then maskInc P (vertexCost P) n t (Fin.tail w) (w 0)
          else 0) = _
    rw [if_pos (show (P.run (Fin.tail w)).isSome = true from hw')]
    simp [maskSum, maskInc, hst]

/-- **`maskV = maskBare` on live histories.** -/
theorem rd_transport_maskV_eq {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    maskV P n T t w = maskBare P n T w := by
  unfold maskV maskT maskBare
  rw [rd_transport_maskSum_live P n t w hw]

/-- The law of the readout hidden data is nonnegative (at any path `(w, ρ)`, which instantiates the
`W`-law clause of `rd4`). -/
theorem rd_transport_hLaw_nonneg {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    {m : ℕ} {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
    {rb bexp n : ℕ} {s T : ℝ} {R : ℕ} (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) : 0 ≤ 𝓜.hLaw ξ h := by
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure 𝓜.μΦ
  have hW : ∀ k, 0 ≤ 𝓜.Wp k := (hH.rd4 w ρ η).Wp_nonneg
  unfold RDModel.hLaw
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (hH.oth.1 _)
  · exact Finset.prod_nonneg fun τ _ => drawLaw_nonneg hξ.1.le hξ.2.le H _
  · exact Finset.prod_nonneg fun τ _ => hW _
  · positivity

/-! ## The node -/

/-- **TRANSPORT** (frozen statement `AHRDNodes.lean:283`, preceded by the `may_assume` hypothesis
`H_revLab_law` = the frozen statement of REVLAB, verbatim). -/
theorem rd_transport
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hB : 2 * (d + 2) ≤ B)
    (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
    (hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits) :
    𝓜.tabE hd ξ n T (fun w Hh h D _ =>
        F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
      𝓜.bareRev ξ n T F := by
  classical
  unfold RDModel.tabE RDModel.bareRev bareE
  refine Finset.sum_le_sum fun w _ => ?_
  have hlive : (P.toTree hd).live w ↔ P.live w := Iff.rfl
  by_cases hl : P.live w
  · -- live: equality termwise
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    have hb : (P.bareRun w).isSome := by simp [hbs]
    rw [if_pos hb]
    have hlm : liveMass (P.toTree hd) w = mass d t := by
      unfold liveMass
      rw [if_pos (hlive.2 hl)]
    rw [hlm, rd_transport_maskV_eq P n T w hl]
    -- the request labels sum out
    have hlab : ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        ∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) = 1 := by
      rw [← Fintype.prod_sum (fun (j : Fin t) (y : Fin (4 + 4) → ReqLab Qlen d) =>
        ∏ i, (reqLabLaw d B Qlen (y i) : ℝ))]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← Fintype.prod_sum (fun (i : Fin (4 + 4)) (l : ReqLab Qlen d) =>
        (reqLabLaw d B Qlen l : ℝ))]
      refine Finset.prod_eq_one fun i _ => ?_
      exact_mod_cast reqLabLaw_sum d B Qlen
    -- the (D, x)-sum is the hit-length average (REVLAB)
    have hA : ∀ (ρ : Fin t → Fin m) (h : 𝓜.Hd),
        ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * F w ρ h (revHits P H κ c B Qlen r₁ w D) =
        ∑ hits : Fin (t + 1) → Fin (H + 1),
          (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) * F w ρ h hits := by
      intro ρ h
      have hR := H_revLab_law hd P H hκ hc B Qlen r₁ hB w hl
        (fun hits _ => ((F w ρ h hits : ℝ) : ℂ))
      beta_reduce at hR
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hR]
      refine Finset.sum_congr rfl fun hits _ => ?_
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hlab, Complex.ofReal_one, one_mul]
    simp_rw [hA]
    -- the hidden priority table average is the posterior average (live `w`)
    have hPr := prior_table_average P hd Qd w hl (X := ℝ)
      (fun ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ hits : Fin (t + 1) → Fin (H + 1),
        (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) * F w ρ h hits)
    simp only [smul_eq_mul] at hPr
    rw [hPr]
    rfl
  · -- dead: the live term vanishes, the bare term is nonnegative
    have hlm : liveMass (P.toTree hd) w = 0 := by
      unfold liveMass
      rw [if_neg (fun h => hl (hlive.1 h))]
    rw [hlm, zero_mul, zero_mul]
    split_ifs
    · have hm : 0 ≤ mass d t := by unfold mass; positivity
      have hmb : 0 ≤ maskBare P n T w := by unfold maskBare; split_ifs <;> norm_num
      refine mul_nonneg (mul_nonneg hm hmb) (Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (postW_nonneg Qd w ρ) (Finset.sum_nonneg fun h _ =>
          mul_nonneg (rd_transport_hLaw_nonneg hd 𝓜 hH hξ w ρ h) (Finset.sum_nonneg fun hits _ =>
            mul_nonneg (Finset.prod_nonneg fun τ _ => rd_transport_revHitLaw_nonneg hd hκ hc _ _)
              (hF _ _ _ _))))
    · exact le_rfl

/-- The same theorem under the name requested by the round-1 workflow task. -/
theorem rd_transport_proof
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hB : 2 * (d + 2) ≤ B)
    (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
    (hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits) :
    𝓜.tabE hd ξ n T (fun w Hh h D _ =>
        F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
      𝓜.bareRev ξ n T F :=
  rd_transport H_revLab_law hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hB F hF

end CritFPTAS.AH.N
