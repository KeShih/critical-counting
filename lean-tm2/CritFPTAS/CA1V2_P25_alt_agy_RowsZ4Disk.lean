import CritFPTAS.CA1V2_P25_alt_agy_RowsBefore
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# CA-1 v2, P25 (`altAgy`). Complex disk holomorphy for `(Z4)` block operators

Establishes:
1. `norm_taylorCoef_le_of_ball`: Cauchy's estimate for `taylorCoef b G`.
2. `stoppedFn_piecesOK` and `stoppedFn_nonreg_mx`: unconditional `PiecesOK` and
   non-regular piece depth `≤ 4 * (L + b + 1)` for `SCShort.stoppedFn` (including `stopped [] = true`).
3. Complex perturbation and holomorphy of `fullV`, `z4fAux`, `blkA`, `z4bA`, and `z4bC`
   on `Metric.ball (0 : ℂ) (2 * diskRad d L)` where
   `diskRad d L = 1 / (12000 * d * 6 ^ d * (16 * d) ^ L)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree SCAn.Poisson
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore

open private nonreg_mx_k6 mem_layoutT0_props_k6 from CritFPTAS.SCProjN_k6_first

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. Cauchy's estimate for `taylorCoef` on a complex ball -/

section CauchyEstimate

/-- Cauchy's coefficient estimate for `taylorCoef b G` from holomorphy on `ball 0 (2 * r)`
and a uniform bound `M` on `closedBall 0 r`. -/
theorem norm_taylorCoef_le_of_ball {G : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (2 * r)))
    (hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖G w‖ ≤ M) (b : ℕ) :
    ‖taylorCoef b G‖ ≤ M * (1 / r) ^ b := by
  let R : NNReal := ⟨r, hr.le⟩
  have hRpos : (0 : NNReal) < R := hr
  have hsub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.ball (0 : ℂ) (2 * r) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    change ‖w‖ ≤ r at hw
    linarith
  have hcd : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) (R : ℝ)) := hdiff.mono hsub
  have hc : HasFPowerSeriesOnBall G (cauchyPowerSeries G 0 R) 0 R :=
    hcd.hasFPowerSeriesOnBall hRpos
  have han : AnalyticAt ℂ G 0 := hc.analyticAt
  have heq : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n G 0 / n.factorial) =
      cauchyPowerSeries G 0 R :=
    han.hasFPowerSeriesAt.eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  have htn : ‖taylorCoef b G‖ = ‖cauchyPowerSeries G 0 R b‖ := by
    have h1 : taylorCoef b G = iteratedDeriv b G 0 / (b.factorial : ℂ) := by
      unfold taylorCoef; rw [div_eq_inv_mul]
    rw [h1, ← FormalMultilinearSeries.ofScalars_norm ℂ (fun n => iteratedDeriv n G 0 / n.factorial) b,
      heq]
  have hI : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 R θ)‖) ≤ M * (2 * Real.pi) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := M) (f := fun θ => ‖G (circleMap 0 R θ)‖)
      (fun θ _ => by
        rw [norm_norm]
        refine hbd _ ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]
        change |r| ≤ r
        rw [abs_of_pos hr])
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    exact (Real.le_norm_self _).trans h1
  have hcp := norm_cauchyPowerSeries_le G 0 R b
  rw [← htn] at hcp
  change ‖taylorCoef b G‖ ≤
    ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 R θ)‖) * |r|⁻¹ ^ b at hcp
  rw [abs_of_pos hr] at hcp
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  calc ‖taylorCoef b G‖
      ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 R θ)‖) *
          (R : ℝ)⁻¹ ^ b := hcp
    _ ≤ ((2 * Real.pi)⁻¹ * (M * (2 * Real.pi))) * (R : ℝ)⁻¹ ^ b := by
        gcongr
    _ = M * (1 / r) ^ b := by
        change ((2 * Real.pi)⁻¹ * (M * (2 * Real.pi))) * r⁻¹ ^ b = M * (1 / r) ^ b
        rw [one_div]; field_simp [h2pi]

end CauchyEstimate

/-! ## 2. Unconditional `PiecesOK` and non-regular piece depth for any `D8.stopped` -/

section StoppedLayout

private lemma stoppedFn_mem_regRoots {n : ℕ} (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ)
    {r : Pos n} (hr : SCShort.stoppedFn L b T0 W θ r = true) :
    (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  unfold SCShort.stoppedFn SCShort.stopSet SCShort.regRootsT0 at hr
  simp only [decide_eq_true_eq, mem_filter, List.mem_toFinset, List.mem_map,
    List.mem_filter, beq_iff_eq] at hr
  obtain ⟨⟨p, ⟨hp, hpk⟩, hp1⟩, _⟩ := hr
  rcases p with ⟨p1, p2⟩
  dsimp only at hpk hp1
  rw [← hp1, ← hpk]
  exact hp

private lemma isRegOf_false_of_stopped_nil {n : ℕ} (L b : ℕ) (T0 : PTree n)
    {stopped : Pos n → Bool} (h0 : stopped [] = true) (r : Pos n) :
    isRegOf L b T0 stopped r = false := by
  have hroot_mem : ∃ k, ([], k) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
    unfold SC.Phi.Layout2.layoutT0
    cases hmx : T0.mx with
    | zero => exact ⟨SC.Phi.Layout2.blockKind L b T0, by simp [SC.Phi.Layout2.layoutAux]⟩
    | succ f =>
      unfold SC.Phi.Layout2.layoutAux
      split_ifs
      · exact ⟨.regular, by simp⟩
      · exact ⟨.last, by simp⟩
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  rw [decide_eq_false_iff_not]
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', List.any_eq_false, not_exists, not_and]
  intro q hq heq
  by_cases hq1 : q.1 = []
  · rw [if_pos (hq1 ▸ h0)] at heq
    have := congrArg Prod.snd heq
    cases this
  · obtain ⟨k, hk⟩ := hroot_mem
    have hfalse := hq.2 ([], k) hk
    have hne : ([] : Pos n) ≠ q.1 := fun h => hq1 h.symm
    simp [h0, hne] at hfalse

/-- For `stopped = SCShort.stoppedFn L b T0 W θ`, `PiecesOK` holds unconditionally
(even if `stopped [] = true`). -/
lemma stoppedFn_piecesOK {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (W θ : Pos n → ℝ) (st : Pos n → Bool) :
    let stopped := SCShort.stoppedFn L b T0 W θ
    PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped) := by
  dsimp only
  set stopped := SCShort.stoppedFn L b T0 W θ
  by_cases h0 : stopped [] = true
  · intro r hr
    rw [isRegOf_false_of_stopped_nil L b T0 h0 r] at hr
    exact absurd hr (by decide)
  · have hstop : StopOK L b T0 stopped := by
      intro r hr
      have hmem := stoppedFn_mem_regRoots L b T0 W θ hr
      have hne : r ≠ [] := fun heq => h0 (heq ▸ hr)
      have hdvd := (mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hmem).1
      obtain ⟨k, hk⟩ := hdvd
      have hkpos : 1 ≤ k := by
        cases k with
        | zero => simp at hk; exact absurd hk hne
        | succ _ => omega
      exact ⟨by rw [hk]; exact Nat.le_mul_of_pos_right L hkpos, hmem⟩
    exact layout_pieces_ok hL hb T0 stopped hstop st

lemma stoppedFn_nonreg_mx {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {T0 : PTree n}
    (hbal : Balanced 4 T0) (W θ : Pos n → ℝ) (st : Pos n → Bool) {r : Pos n}
    (hroot : r = [] ∨ ∃ r0 s0 : Pos n,
      isRegOf L b T0 (SCShort.stoppedFn L b T0 W θ) r0 = true ∧ s0.length = L ∧ r = r0 ++ s0)
    (hnr : isRegOf L b T0 (SCShort.stoppedFn L b T0 W θ) r = false)
    {s : PTree n} (hs : (actT b T0 (SCShort.stoppedFn L b T0 W θ) st).sub r = some s) :
    s.mx ≤ 4 * (L + b + 1) := by
  set stopped := SCShort.stoppedFn L b T0 W θ
  by_cases h0 : stopped [] = true
  · have hrnil : r = [] := by
      rcases hroot with rfl | ⟨r0, _, hr0, _, _⟩
      · rfl
      · rw [isRegOf_false_of_stopped_nil L b T0 h0 r0] at hr0
        exact absurd hr0 (by decide)
    subst hrnil
    rw [sub_nil] at hs
    cases hs
    have hshort_mx : (shortAt b T0 stopped).mx ≤ b + 1 := by
      cases T0 with
      | leaf => simp [shortAt]
      | node c =>
        simp only [shortAt, h0, ↓reduceIte]
        exact mx_cap_le (PTree.node c) (b + 1)
    have hprom_mx : ∀ (t : PTree n) (st' : Pos n → Bool), (promAt t st').mx ≤ t.mx := by
      intro t
      induction t with
      | leaf => intro _; simp [promAt]
      | node c ih =>
        intro st'
        unfold promAt
        split_ifs
        · simp
        · rw [mx_node, mx_node]
          exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
            (ih i _).trans (Finset.le_sup (f := fun j => (c j).mx) (mem_univ i))) 1
    exact (hprom_mx _ st).trans (by omega)
  · have hstop : StopOK L b T0 stopped := by
      intro r' hr'
      have hmem := stoppedFn_mem_regRoots L b T0 W θ hr'
      have hne : r' ≠ [] := fun heq => h0 (heq ▸ hr')
      have hdvd := (mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hmem).1
      obtain ⟨k, hk⟩ := hdvd
      have hkpos : 1 ≤ k := by
        cases k with
        | zero => simp at hk; exact absurd hk hne
        | succ _ => omega
      exact ⟨by rw [hk]; exact Nat.le_mul_of_pos_right L hkpos, hmem⟩
    exact nonreg_mx_k6 hL hbal hstop st hroot hnr hs

end StoppedLayout

/-! ## 3. Complex perturbation and holomorphy of `fullV`, `z4f`, `z4bA`, `z4bC` -/

section ComplexBlock

/-- Perturbation slack `δ` for shell probabilities around `[0, 1]`. -/
def diskDelta (d L : ℕ) : ℝ :=
  1 / (2000 * (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L)

/-- Cauchy radius `r₀ = δ / 6` (we establish holomorphy on `ball 0 (2 * r₀)`). -/
def diskRad (d L : ℕ) : ℝ := diskDelta d L / 6

lemma diskDelta_pos {d : ℕ} (hd : 2 ≤ d) (L : ℕ) : 0 < diskDelta d L := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold diskDelta; positivity

lemma diskRad_pos {d : ℕ} (hd : 2 ≤ d) (L : ℕ) : 0 < diskRad d L := by
  unfold diskRad; exact div_pos (diskDelta_pos hd L) (by norm_num)

lemma diskDelta_le_one {d : ℕ} (hd : 2 ≤ d) (L : ℕ) : diskDelta d L ≤ 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h2 : (1 : ℝ) ≤ (6 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (16 * (d : ℝ)) ^ L := one_le_pow₀ (by linarith)
  have hden : (1 : ℝ) ≤ 2000 * (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L := by
    have h12 : (1 : ℝ) ≤ (d : ℝ) * (6 : ℝ) ^ d := by nlinarith
    have h123 : (1 : ℝ) ≤ (d : ℝ) * (6 : ℝ) ^ d * (16 * (d : ℝ)) ^ L := by nlinarith
    linarith
  unfold diskDelta
  exact (div_le_one (by positivity)).mpr hden

lemma diskDelta_full_le {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    (16 * (d : ℝ)) ^ L * diskDelta d L ≤ 1 / (16 * (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpow_pos : (0 : ℝ) < (16 * (d : ℝ)) ^ L := by positivity
  have h6 : (36 : ℝ) ≤ (6 : ℝ) ^ d :=
    (by norm_num : (36 : ℝ) = 6 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) hd)
  have h16 : 16 * (d : ℝ) ≤ 2000 * (d : ℝ) * (6 : ℝ) ^ d := by nlinarith
  unfold diskDelta
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h16 hpow_pos.le
  nlinarith

lemma norm_prod_sub_prod_le {α : Type*} [DecidableEq α] (s : Finset α) (a b : α → ℂ)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * M ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
      rw [norm_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ha i (mem_insert_of_mem hi))
    have hih := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi)) (fun i hi => hd i (mem_insert_of_mem hi))
    have h1 : ‖(a x - b x) * ∏ i ∈ s, a i‖ ≤ M ^ s.card * δ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul hpa (hd x (mem_insert_self x s)) (norm_nonneg _) (by positivity)
    have h2 : ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ ≤ M * ((s.card : ℝ) * M ^ s.card * δ) := by
      rw [norm_mul]
      exact mul_le_mul (hb x (mem_insert_self x s)) hih (norm_nonneg _) (by linarith)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    push_cast
    rw [pow_succ]
    have hterm1 : M ^ s.card * δ ≤ M ^ s.card * M * δ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM) hδ
    linarith

lemma psiK_complex_perturb {n : ℕ} (hd : 2 ≤ n + 1) {q : Fin (n + 1) → ℂ} {x : Fin (n + 1) → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 16 * ((n + 1 : ℕ) : ℝ) * δ ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hq : ∀ i, ‖q i - (x i : ℂ)‖ ≤ δ) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)‖ ∧
    ‖psiK q - (psiK (𝕜 := ℝ) x : ℂ)‖ ≤ 16 * ((n + 1 : ℕ) : ℝ) * δ := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have h1d_pow : (1 + δ) ^ (n + 1) ≤ 2 := by
    have h1 : (1 + δ) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * δ) := by
      calc (1 + δ) ^ (n + 1) ≤ (Real.exp δ) ^ (n + 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * δ) := by rw [← Real.exp_nat_mul]
    have h2 : ((n + 1 : ℕ) : ℝ) * δ ≤ 1 / 16 := by linarith
    have he : Real.exp (1 / 16 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 16 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have h2' : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans he)
  have hprod_diff : ‖∏ i : Fin (n + 1), (1 - q i) - ∏ i : Fin (n + 1), (1 - (x i : ℂ))‖ ≤
      2 * ((n + 1 : ℕ) : ℝ) * δ := by
    have h := norm_prod_sub_prod_le (univ : Finset (Fin (n + 1)))
      (fun i => 1 - q i) (fun i => 1 - (x i : ℂ)) (M := 1 + δ) (δ := δ)
      (by linarith) hδ0
      (fun i _ => by
        have hxi : ‖1 - (x i : ℂ)‖ ≤ 1 := by
          rw [show (1 : ℂ) - (x i : ℂ) = ((1 - x i : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hx i).2])]
          linarith [(hx i).1]
        have htri : 1 - q i = (1 - (x i : ℂ)) - (q i - (x i : ℂ)) := by ring
        rw [htri]; exact (norm_sub_le _ _).trans (by linarith [hq i]))
      (fun i _ => by
        rw [show (1 : ℂ) - (x i : ℂ) = ((1 - x i : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hx i).2])]
        linarith [(hx i).1])
      (fun i _ => by
        have : (1 - q i) - (1 - (x i : ℂ)) = -(q i - (x i : ℂ)) := by ring
        rw [this, norm_neg]; exact hq i)
    simp only [card_univ, Fintype.card_fin] at h
    calc _ ≤ ((n + 1 : ℕ) : ℝ) * (1 + δ) ^ (n + 1) * δ := h
      _ ≤ ((n + 1 : ℕ) : ℝ) * 2 * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1d_pow (by positivity)) hδ0
      _ = 2 * ((n + 1 : ℕ) : ℝ) * δ := by ring
  set u : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)
  set u0 : ℝ := lamc (n + 1) * ∏ i, (1 - x i)
  have hu0_nn : 0 ≤ u0 := mul_nonneg (lamc_pos hd).le (prod_nonneg fun i _ => by linarith [(hx i).2])
  have hlam4 : lamc (n + 1) ≤ 4 := CriticalCounting.lamC_le_four hd
  have hu_diff : ‖u - (u0 : ℂ)‖ ≤ 8 * ((n + 1 : ℕ) : ℝ) * δ := by
    have heq : u - (u0 : ℂ) = ((lamc (n + 1) : ℝ) : ℂ) *
        (∏ i : Fin (n + 1), (1 - q i) - ∏ i : Fin (n + 1), (1 - (x i : ℂ))) := by
      simp only [u, u0]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lamc_pos hd)]
    calc _ ≤ 4 * (2 * ((n + 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul hlam4 hprod_diff (norm_nonneg _) (by norm_num)
      _ = 8 * ((n + 1 : ℕ) : ℝ) * δ := by ring
  have hden_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + u‖ := by
    have h1 : ‖(1 : ℂ) + (u0 : ℂ)‖ = 1 + u0 := by
      rw [show (1 : ℂ) + (u0 : ℂ) = ((1 + u0 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have htri : ‖((1 : ℂ) + (u0 : ℂ)) - ((1 : ℂ) + u)‖ = ‖u - (u0 : ℂ)‖ := by
      rw [show (1 : ℂ) + (u0 : ℂ) - (1 + u) = -(u - (u0 : ℂ)) by ring, norm_neg]
    have hsub := norm_sub_norm_le ((1 : ℂ) + (u0 : ℂ)) ((1 : ℂ) + u)
    rw [h1, htri] at hsub
    linarith
  refine ⟨hden_lb, ?_⟩
  have hne1 : (1 : ℂ) + u ≠ 0 := by intro h0; rw [h0, norm_zero] at hden_lb; linarith
  have hne0 : (1 : ℂ) + (u0 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) + (u0 : ℂ) = ((1 + u0 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hpsi_eq : psiK q - (psiK (𝕜 := ℝ) x : ℂ) = (u - (u0 : ℂ)) / (((1 : ℂ) + u) * ((1 : ℂ) + (u0 : ℂ))) := by
    have hpsi0 : (psiK (𝕜 := ℝ) x : ℂ) = (u0 : ℂ) / ((1 : ℂ) + (u0 : ℂ)) := by
      simp only [psiK, u0, RCLike.ofReal_real_eq_id]; push_cast; rfl
    rw [psiK, hpsi0]
    change u / (1 + u) - (u0 : ℂ) / (1 + (u0 : ℂ)) = _
    field_simp [hne1, hne0]; ring
  rw [hpsi_eq, norm_div, norm_mul]
  have hden_prod : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + u‖ * ‖(1 : ℂ) + (u0 : ℂ)‖ := by
    have h1 : ‖(1 : ℂ) + (u0 : ℂ)‖ = 1 + u0 := by
      rw [show (1 : ℂ) + (u0 : ℂ) = ((1 + u0 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [h1]; nlinarith
  rw [div_le_iff₀ (by linarith)]
  calc ‖u - (u0 : ℂ)‖ ≤ 16 * ((n + 1 : ℕ) : ℝ) * δ * (1 / 2) := by linarith
    _ ≤ 16 * ((n + 1 : ℕ) : ℝ) * δ * (‖(1 : ℂ) + u‖ * ‖(1 : ℂ) + (u0 : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hden_prod (by positivity)

private lemma fullV_real_congr {n : ℕ} : ∀ (k : ℕ) (f g : Pos n → ℝ),
    (∀ γ, γ.length = k → f γ = g γ) → fullV (𝕜 := ℝ) k f = fullV (𝕜 := ℝ) k g
  | 0, f, g, hfg => by simp [fullV, hfg [] rfl]
  | k + 1, f, g, hfg => by
      simp only [fullV]; congr 1; funext j
      exact fullV_real_congr k _ _ fun γ hγ => hfg (j :: γ) (by simp [hγ])

lemma fullV_complex_perturb {n : ℕ} (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ) (t : Pos n → ℂ) (x : Pos n → ℝ) (δ : ℝ),
      0 ≤ δ → (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) →
      (∀ γ, γ.length = h → 0 ≤ x γ ∧ x γ ≤ 1 ∧ ‖t γ - (x γ : ℂ)‖ ≤ δ) →
      ‖fullV (𝕜 := ℂ) h t - (fullV (𝕜 := ℝ) h x : ℂ)‖ ≤ (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ
  | 0, t, x, δ, _, _, hx => by
      simpa [fullV] using (hx [] rfl).2.2
  | h + 1, t, x, δ, hδ0, hδ, hx => by
      have hd1 : (1 : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
        linarith
      have hδ_prev : (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
        have hpow : (16 * ((n + 1 : ℕ) : ℝ)) ^ h ≤ (16 * ((n + 1 : ℕ) : ℝ)) ^ (h + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hd1
        exact (mul_le_mul_of_nonneg_right hpow hδ0).trans hδ
      have hih : ∀ i : Fin (n + 1),
          0 ≤ fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) ∧
          fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) ≤ 1 ∧
          ‖fullV (𝕜 := ℂ) h (fun γ => t (i :: γ)) -
            (fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) : ℂ)‖ ≤
            (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ := fun i => by
        have h01 := fullV_real_mem01 hd h (fun γ => if γ.length = h then x (i :: γ) else 0)
          (fun γ => by
            split_ifs with hlen
            · exact ⟨(hx (i :: γ) (by simp [hlen])).1, (hx (i :: γ) (by simp [hlen])).2.1⟩
            · norm_num)
        have heq := fullV_real_congr h (fun γ => x (i :: γ))
          (fun γ => if γ.length = h then x (i :: γ) else 0)
          (fun γ hγ => by simp [hγ])
        rw [← heq] at h01
        exact ⟨h01.1, h01.2, fullV_complex_perturb hd h _ _ δ hδ0 hδ_prev
          (fun γ hγ => hx (i :: γ) (by simp [hγ]))⟩
      have hδ' : 16 * ((n + 1 : ℕ) : ℝ) * ((16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ) ≤ 1 := by
        rw [← mul_assoc, ← pow_succ']
        exact hδ.trans ((div_le_one (by positivity)).mpr hd1)
      have hstep := (psiK_complex_perturb hd (by positivity) hδ'
        (fun i => ⟨(hih i).1, (hih i).2.1⟩) (fun i => (hih i).2.2)).2
      simp only [fullV]
      simpa only [pow_succ', mul_assoc] using hstep

lemma fullV_differentiableOn {n : ℕ} (hd : 2 ≤ n + 1) {U : Set ℂ} :
    ∀ (h : ℕ) (F : Pos n → ℂ → ℂ) (x : Pos n → ℝ) (δ : ℝ),
      0 ≤ δ → (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) →
      (∀ γ, γ.length = h → DifferentiableOn ℂ (F γ) U ∧
        0 ≤ x γ ∧ x γ ≤ 1 ∧ ∀ w ∈ U, ‖F γ w - (x γ : ℂ)‖ ≤ δ) →
      DifferentiableOn ℂ (fun w => fullV (𝕜 := ℂ) h (fun γ => F γ w)) U
  | 0, F, _, _, _, _, hF => by simpa [fullV] using (hF [] rfl).1
  | h + 1, F, x, δ, hδ0, hδ, hF => by
      have hd1 : (1 : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
        linarith
      have hδ_prev : (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
        have hpow : (16 * ((n + 1 : ℕ) : ℝ)) ^ h ≤ (16 * ((n + 1 : ℕ) : ℝ)) ^ (h + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hd1
        exact (mul_le_mul_of_nonneg_right hpow hδ0).trans hδ
      have hchild_diff : ∀ i : Fin (n + 1),
          DifferentiableOn ℂ (fun w => fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w)) U :=
        fun i => fullV_differentiableOn hd h (fun γ => F (i :: γ)) (fun γ => x (i :: γ)) δ hδ0 hδ_prev
          (fun γ hγ => hF (i :: γ) (by simp [hγ]))
      have hprod_diff : DifferentiableOn ℂ
          (fun w => ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w))) U :=
        DifferentiableOn.fun_finsetProd fun i _ => (differentiableOn_const 1).sub (hchild_diff i)
      have hnum_diff : DifferentiableOn ℂ
          (fun w => ((lamc (n + 1) : ℝ) : ℂ) *
            ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w))) U :=
        (differentiableOn_const _).mul hprod_diff
      have hden_diff : DifferentiableOn ℂ
          (fun w => (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
            ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w))) U :=
        (differentiableOn_const 1).add hnum_diff
      simp only [fullV, psiK]
      refine hnum_diff.div hden_diff fun w hw => ?_
      have hδ' : 16 * ((n + 1 : ℕ) : ℝ) * ((16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ) ≤ 1 := by
        rw [← mul_assoc, ← pow_succ']
        exact hδ.trans ((div_le_one (by positivity)).mpr hd1)
      have hch_mem : ∀ i : Fin (n + 1),
          0 ≤ fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) ∧
          fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) ≤ 1 ∧
          ‖fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w) -
            (fullV (𝕜 := ℝ) h (fun γ => x (i :: γ)) : ℂ)‖ ≤
            (16 * ((n + 1 : ℕ) : ℝ)) ^ h * δ := fun i => by
        have h01 := fullV_real_mem01 hd h (fun γ => if γ.length = h then x (i :: γ) else 0)
          (fun γ => by
            split_ifs with hlen
            · exact ⟨(hF (i :: γ) (by simp [hlen])).2.1, (hF (i :: γ) (by simp [hlen])).2.2.1⟩
            · norm_num)
        rw [fullV_real_congr h _ (fun γ => x (i :: γ)) (fun γ hγ => by simp [hγ])] at h01
        exact ⟨h01.1, h01.2, fullV_complex_perturb hd h _ _ δ hδ0 hδ_prev
          (fun γ hγ => ⟨(hF (i :: γ) (by simp [hγ])).2.1, (hF (i :: γ) (by simp [hγ])).2.2.1,
            (hF (i :: γ) (by simp [hγ])).2.2.2 w hw⟩)⟩
      have hlb := (psiK_complex_perturb hd (by positivity) hδ'
        (fun i => ⟨(hch_mem i).1, (hch_mem i).2.1⟩) (fun i => (hch_mem i).2.2)).1
      intro h0
      change (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
        ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) h (fun γ => F (i :: γ) w)) = 0 at h0
      rw [h0, norm_zero] at hlb
      linarith

/-- Real `w = 0` reference value for `z4fAux`. -/
def z4f0 {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) : ℕ → Pos n → ℝ
  | 0, v => tf (actT b T0 stopped st) σ ov v
  | _ + 1, v =>
      match ov with
      | some (a, pa) =>
          if v = a then pa
          else if isRegOf L b T0 stopped v = true then tf (promAt T0 st) σ ov v
          else tf (actT b T0 stopped st) σ ov v
      | none =>
          if isRegOf L b T0 stopped v = true then tf (promAt T0 st) σ none v
          else tf (actT b T0 stopped st) σ none v

lemma z4f0_mem01 {n : ℕ} (hd : 2 ≤ n + 1) (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1)
    (σ : Pos n → Bool) : ∀ (fuel : ℕ) (v : Pos n),
    0 ≤ z4f0 L b T0 stopped st ov σ fuel v ∧ z4f0 L b T0 stopped st ov σ fuel v ≤ 1
  | 0, v => tf_mem01 hd _ σ ov hov v
  | _ + 1, v => by
      cases ov with
      | none =>
        simp only [z4f0]
        split_ifs <;> exact tf_mem01 hd _ σ none (fun _ _ h => by cases h) v
      | some ap =>
        simp only [z4f0]
        split_ifs
        · exact hov ap.1 ap.2 rfl
        · exact tf_mem01 hd _ σ (some ap) hov v
        · exact tf_mem01 hd _ σ (some ap) hov v

lemma z4fAux_disk_props {n : ℕ} (hd : 2 ≤ n + 1) (L b : ℕ) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1) (σ : Pos n → Bool) :
    ∀ (fuel : ℕ) (v : Pos n),
      DifferentiableOn ℂ (fun w => SCShort.z4fAux L b T0 stopped st ov σ w fuel v)
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
        ‖SCShort.z4fAux L b T0 stopped st ov σ w fuel v -
          (z4f0 L b T0 stopped st ov σ fuel v : ℂ)‖ ≤ diskDelta (n + 1) L := by
  have hδ0 : 0 ≤ diskDelta (n + 1) L := (diskDelta_pos hd L).le
  have hδ_full : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L ≤
      1 / (16 * ((n + 1 : ℕ) : ℝ)) := diskDelta_full_le hd L
  have hd1 : (1 : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hδ_le1 : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L ≤ 1 :=
    hδ_full.trans ((div_le_one (by positivity)).mpr hd1)
  intro fuel
  induction fuel with
  | zero =>
    intro v
    refine ⟨differentiableOn_const _, fun w _ => ?_⟩
    simp [SCShort.z4fAux, z4f0, hδ0]
  | succ fuel ih =>
    intro v
    have hbranch : ∀ (ov' : Option (Pos n × ℝ)),
        (∀ a pa, ov' = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1) →
        (∀ u, DifferentiableOn ℂ (fun w => SCShort.z4fAux L b T0 stopped st ov' σ w fuel u)
          (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
            ‖SCShort.z4fAux L b T0 stopped st ov' σ w fuel u -
              (z4f0 L b T0 stopped st ov' σ fuel u : ℂ)‖ ≤ diskDelta (n + 1) L) →
        let f0v : ℂ := (tf (promAt T0 st) σ ov' v : ℂ)
        DifferentiableOn ℂ (fun w => f0v + w * (fullV (𝕜 := ℂ) L
          (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)) - f0v))
          (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
          ‖(f0v + w * (fullV (𝕜 := ℂ) L
            (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)) - f0v)) - f0v‖ ≤
            diskDelta (n + 1) L := by
      intro ov' hov' hih'
      dsimp only
      have hfull_diff : DifferentiableOn ℂ
          (fun w => fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)))
          (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) :=
        fullV_differentiableOn hd L
          (fun s w => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s))
          (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s))
          (diskDelta (n + 1) L) hδ0 hδ_full
          (fun s _ => ⟨(hih' (v ++ s)).1, (z4f0_mem01 hd L b T0 stopped st ov' hov' σ fuel (v ++ s)).1,
            (z4f0_mem01 hd L b T0 stopped st ov' hov' σ fuel (v ++ s)).2, (hih' (v ++ s)).2⟩)
      refine ⟨(differentiableOn_const _).add (differentiableOn_id.mul (hfull_diff.sub (differentiableOn_const _))),
        fun w hw => ?_⟩
      rw [add_sub_cancel_left, norm_mul]
      have hw_lt : ‖w‖ < diskDelta (n + 1) L / 3 := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        unfold diskRad at hw; linarith
      have hpert := fullV_complex_perturb hd L
        (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s))
        (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s))
        (diskDelta (n + 1) L) hδ0 hδ_full
        (fun s _ => ⟨(z4f0_mem01 hd L b T0 stopped st ov' hov' σ fuel (v ++ s)).1,
          (z4f0_mem01 hd L b T0 stopped st ov' hov' σ fuel (v ++ s)).2, (hih' (v ++ s)).2 w hw⟩)
      have hreal_full := fullV_real_mem01 hd L (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s))
        (fun s => z4f0_mem01 hd L b T0 stopped st ov' hov' σ fuel (v ++ s))
      have hreal_f0 := tf_mem01 hd (promAt T0 st) σ ov' hov' v
      have hreal_diff : ‖(fullV (𝕜 := ℝ) L (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s)) : ℂ) -
          (tf (promAt T0 st) σ ov' v : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hreal_full.1, hreal_full.2, hreal_f0.1, hreal_f0.2]
      have hsub_le : ‖fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)) -
          (tf (promAt T0 st) σ ov' v : ℂ)‖ ≤ 2 := by
        have htri : fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)) -
            (tf (promAt T0 st) σ ov' v : ℂ) =
            (fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 stopped st ov' σ w fuel (v ++ s)) -
              (fullV (𝕜 := ℝ) L (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s)) : ℂ)) +
            ((fullV (𝕜 := ℝ) L (fun s => z4f0 L b T0 stopped st ov' σ fuel (v ++ s)) : ℂ) -
              (tf (promAt T0 st) σ ov' v : ℂ)) := by ring
        rw [htri]
        exact (norm_add_le _ _).trans (by linarith [hpert, hδ_le1, hreal_diff])
      calc ‖w‖ * ‖fullV (𝕜 := ℂ) L _ - (tf (promAt T0 st) σ ov' v : ℂ)‖
          ≤ (diskDelta (n + 1) L / 3) * 2 := mul_le_mul hw_lt.le hsub_le (norm_nonneg _) (by positivity)
        _ ≤ diskDelta (n + 1) L := by linarith
    cases ov with
    | none =>
      simp only [SCShort.z4fAux, z4f0]
      by_cases hreg : isRegOf L b T0 stopped v = true
      · simp only [if_pos hreg]
        exact hbranch none (fun _ _ h => by cases h) ih
      · simp only [if_neg hreg]
        exact ⟨differentiableOn_const _, fun _ _ => by simp [hδ0]⟩
    | some ap =>
      simp only [SCShort.z4fAux, z4f0]
      by_cases hva : v = ap.1
      · simp only [if_pos hva]
        exact ⟨differentiableOn_const _, fun _ _ => by simp [hδ0]⟩
      · simp only [if_neg hva]
        by_cases hreg : isRegOf L b T0 stopped v = true
        · simp only [if_pos hreg]
          exact hbranch (some ap) hov ih
        · simp only [if_neg hreg]
          exact ⟨differentiableOn_const _, fun _ _ => by simp [hδ0]⟩

private lemma trunc_shortAt_prom {n : ℕ} (b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) :
    ∀ (v : Pos n) (c : Fin (n + 1) → PTree n),
      (actT b T0 stopped st).sub v = some (.node c) →
      ∃ c', (promAt T0 st).sub v = some (.node c') := by
  have haux : ∀ (t : PTree n) (sp st' : Pos n → Bool) (v : Pos n) (c : Fin (n + 1) → PTree n),
      (promAt (shortAt b t sp) st').sub v = some (.node c) →
      ∃ c', (promAt t st').sub v = some (.node c') := by
    intro t
    induction t with
    | leaf =>
      intro sp st' v c hv
      simp [shortAt, promAt] at hv
      cases v <;> simp [PTree.sub] at hv
    | node ch ih =>
      intro sp st' v c hv
      have hcap : ∀ (r : ℕ) (t0 : PTree n) (st0 : Pos n → Bool) (u : Pos n) (c0 : Fin (n + 1) → PTree n),
          (promAt (cap r t0) st0).sub u = some (.node c0) →
          ∃ c', (promAt t0 st0).sub u = some (.node c') := by
        intro r
        induction r with
        | zero =>
          intro t0 st0 u c0 hu
          rw [cap_zero] at hu; simp [promAt] at hu
          cases u <;> simp [PTree.sub] at hu
        | succ r ihr =>
          intro t0 st0 u c0 hu
          cases t0 with
          | leaf =>
            rw [cap_leaf] at hu; simp [promAt] at hu
            cases u <;> simp [PTree.sub] at hu
          | node ch0 =>
            rw [cap_node] at hu
            unfold promAt at hu ⊢
            split_ifs at hu with hleaf
            · cases u <;> simp [PTree.sub] at hu
            · have hno : ¬ ∃ i, isLeaf (ch0 i) = true ∧ st0 [i] = true := by
                rintro ⟨i, hi, hst⟩
                apply hleaf
                refine ⟨i, ?_, hst⟩
                dsimp only
                cases hc : ch0 i with
                | leaf => rw [cap_leaf]; rfl
                | node _ => simp [hc, isLeaf] at hi
              rw [if_neg hno]
              cases u with
              | nil => exact ⟨_, rfl⟩
              | cons j u' =>
                simp only [PTree.sub] at hu ⊢
                exact ihr (ch0 j) (fun δ => st0 (j :: δ)) u' c0 hu
      unfold shortAt at hv
      split_ifs at hv with hsp
      · exact hcap (b + 1) (.node ch) st' v c hv
      · unfold promAt at hv ⊢
        split_ifs at hv with hleaf
        · cases v <;> simp [PTree.sub] at hv
        · have hno : ¬ ∃ i, isLeaf (ch i) = true ∧ st' [i] = true := by
            rintro ⟨i, hi, hst⟩
            apply hleaf
            refine ⟨i, ?_, hst⟩
            dsimp only
            cases hc : ch i with
            | leaf => simp [shortAt, isLeaf]
            | node _ => simp [hc, isLeaf] at hi
          rw [if_neg hno]
          cases v with
          | nil => exact ⟨_, rfl⟩
          | cons j v' =>
            simp only [PTree.sub] at hv ⊢
            exact ih j (fun δ => sp (j :: δ)) (fun δ => st' (j :: δ)) v' c hv
  exact haux T0 stopped st

lemma z4f0_shell_le_four_fifths {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (hok : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σ : Pos n → Bool) (fuel : ℕ) {r : Pos n} (hr : isRegOf L b T0 stopped r = true)
    (γ : Pos n) (hγ : γ.length = L) :
    0 ≤ z4f0 L b T0 stopped st ov σ fuel (r ++ γ) ∧
    z4f0 L b T0 stopped st ov σ fuel (r ++ γ) ≤ 4 / 5 := by
  obtain ⟨s, hs, hmn⟩ := hok r hr
  obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := s) γ (by omega)
  obtain ⟨c, hc⟩ := mn_pos_iff.1 (by omega : 1 ≤ sv.mn)
  subst hc
  have hsub_act : (actT b T0 stopped st).sub (r ++ γ) = some (.node c) := by
    rw [sub_append _ _ hs]; exact hsv
  obtain ⟨c', hsub_prom⟩ := trunc_shortAt_prom b T0 stopped st (r ++ γ) c hsub_act
  have hact := tf_le_four_fifths_of_node hd (actT b T0 stopped st) σ ov hov hsub_act
  have hprom := tf_le_four_fifths_of_node hd (promAt T0 st) σ ov hov hsub_prom
  cases fuel with
  | zero => exact hact
  | succ _ =>
    cases ov with
    | none =>
      simp only [z4f0]
      split_ifs <;> assumption
    | some ap =>
      simp only [z4f0]
      split_ifs
      · exact hov ap.1 ap.2 rfl
      · exact hprom
      · exact hact

/-- Explicit complex bound constant for `z4bC` and `lC` at height `L ≤ B`. -/
def projCCplx (d L B : ℕ) : ℝ :=
  2 * ((1 + 2 * ((d : ℝ) ^ B)) * (5 * (d : ℝ)) ^ (2 * d ^ B) *
    (3 + (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3))

lemma projCCplx_nonneg (d L B : ℕ) : 0 ≤ projCCplx d L B := by unfold projCCplx; positivity

lemma projC_le_projCCplx (d L B : ℕ) : projC d L B ≤ projCCplx d L B := by
  unfold projC projCCplx
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
  have hbase : (25 * (5 : ℝ) ^ d) ^ L ≤ (400 * (10 : ℝ) ^ d) ^ L :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity) (by norm_num)) L
  have hmul : (d : ℝ) ^ L * (25 * (5 : ℝ) ^ d) ^ L ≤ (d : ℝ) ^ L * (400 * (10 : ℝ) ^ d) ^ L * 3 := by
    have := mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ L)
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ L) (by positivity : (0 : ℝ) ≤ (400 * (10 : ℝ) ^ d) ^ L)]
  linarith

private lemma hK_k2F_disk {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} (h : ℕ) (hhL : h + 1 ≤ L)
    {U : Set ℂ} (F : Pos n → ℂ → ℂ) (x : Pos n → ℝ)
    (hF : ∀ γ, γ.length = h + 1 → DifferentiableOn ℂ (F γ) U ∧
      0 ≤ x γ ∧ x γ ≤ 4 / 5 ∧ ∀ w ∈ U, ‖F γ w - (x γ : ℂ)‖ ≤ diskDelta (n + 1) L)
    (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n) :
    DifferentiableOn ℂ (fun w => k2F (𝕜 := ℂ) h (fun γ => F γ w) τ j s) U ∧
    ∀ w ∈ U, ‖k2F (𝕜 := ℂ) h (fun γ => F γ w) τ j s‖ ≤ 400 * (10 : ℝ) ^ (n + 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hδ0 : 0 ≤ diskDelta (n + 1) L := (diskDelta_pos hd L).le
  set η : ℝ := 1 / (2000 * ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1))
  have hη_pos : 0 < η := by positivity
  have hη_eq : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L = η := by
    unfold diskDelta η
    have hne : (16 * ((n + 1 : ℕ) : ℝ)) ^ L ≠ 0 := by positivity
    field_simp [hne]
  have hpow_le : ∀ k ≤ L, (16 * ((n + 1 : ℕ) : ℝ)) ^ k * diskDelta (n + 1) L ≤ η := fun k hk => by
    rw [← hη_eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk) hδ0
  have hη_small : η ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
    unfold η
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (36 : ℝ) ≤ (6 : ℝ) ^ (n + 1) :=
      (by norm_num : (36 : ℝ) = 6 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) hd)
    nlinarith
  have hη_2000 : η ≤ 1 / 2000 := by
    unfold η
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) := by nlinarith
    nlinarith
  have hfull_diff : DifferentiableOn ℂ (fun w => fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)) U :=
    fullV_differentiableOn hd (h + 1) F x (diskDelta (n + 1) L) hδ0
      ((hpow_le (h + 1) hhL).trans hη_small)
      (fun γ hγ => ⟨(hF γ hγ).1, (hF γ hγ).2.1, (hF γ hγ).2.2.1.trans (by norm_num), (hF γ hγ).2.2.2⟩)
  have hchild_diff : ∀ k : Fin (n + 1),
      DifferentiableOn ℂ (fun w => fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w)) U := fun k =>
    fullV_differentiableOn hd h (fun γ => F (k :: γ)) (fun γ => x (k :: γ)) (diskDelta (n + 1) L) hδ0
      ((hpow_le h (by omega)).trans hη_small)
      (fun γ hγ => ⟨(hF (k :: γ) (by simp [hγ])).1, (hF (k :: γ) (by simp [hγ])).2.1,
        (hF (k :: γ) (by simp [hγ])).2.2.1.trans (by norm_num), (hF (k :: γ) (by simp [hγ])).2.2.2⟩)
  have hfull_pert : ∀ w ∈ U,
      ‖fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) - (fullV (𝕜 := ℝ) (h + 1) x : ℂ)‖ ≤ η := fun w hw =>
    (fullV_complex_perturb hd (h + 1) _ x _ hδ0 ((hpow_le (h + 1) hhL).trans hη_small)
      (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1.trans (by norm_num), (hF γ hγ).2.2.2 w hw⟩)).trans
      (hpow_le (h + 1) hhL)
  have hchild_pert : ∀ (k : Fin (n + 1)) (w : ℂ), w ∈ U →
      ‖fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)‖ ≤ η :=
    fun k w hw =>
      (fullV_complex_perturb hd h _ _ _ hδ0 ((hpow_le h (by omega)).trans hη_small)
        (fun γ hγ => ⟨(hF (k :: γ) (by simp [hγ])).2.1,
          (hF (k :: γ) (by simp [hγ])).2.2.1.trans (by norm_num),
          (hF (k :: γ) (by simp [hγ])).2.2.2 w hw⟩)).trans (hpow_le h (by omega))
  have hreal_fv := fullV_real_le_four_fifths hd (h + 1) x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩)
  have hreal_ch : ∀ k : Fin (n + 1),
      0 ≤ fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) ∧ fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) ≤ 4 / 5 :=
    fun k => fullV_real_le_four_fifths hd h _ (fun γ hγ => ⟨(hF (k :: γ) (by simp [hγ])).2.1,
      (hF (k :: γ) (by simp [hγ])).2.2.1⟩)
  have hden_ch : ∀ (k : Fin (n + 1)) (w : ℂ), w ∈ U →
      (1 / 10 : ℝ) ≤ ‖(1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w)‖ := fun k w hw => by
    have h1 : ‖(1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)‖ =
        1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [(hreal_ch k).2])]
    have htri : ((1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)) -
        ((1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w)) =
        fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ) := by ring
    have hsub := norm_sub_norm_le ((1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ))
      ((1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w))
    rw [h1, htri] at hsub
    linarith [(hreal_ch k).2, hchild_pert k w hw, hη_2000]
  have hhK_props : ∀ (τ' : Pos n → Bool) (k : Fin (n + 1)),
      DifferentiableOn ℂ (fun w => hK (𝕜 := ℂ) h (fun γ => F γ w) τ' k) U ∧
      ∀ w ∈ U, ‖hK (𝕜 := ℂ) h (fun γ => F γ w) τ' k‖ ≤ 10 ∧
        ‖hK (𝕜 := ℂ) h (fun γ => F γ w) τ' k - (hK (𝕜 := ℝ) h x τ' k : ℂ)‖ ≤ 50 * η := by
    intro τ' k
    have hnum_eq : fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (τ' (k :: δ))) =
        (fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (τ' (k :: δ))) : ℂ) := by
      have hb : (fun δ => bK (𝕜 := ℂ) (τ' (k :: δ))) =
          fun δ => ((bK (𝕜 := ℝ) (τ' (k :: δ)) : ℝ) : ℂ) := by
        funext δ; cases τ' (k :: δ) <;> simp [bK]
      rw [hb]
      exact (k1_ofReal h _).1
    have hnum01 := fullV_real_mem01 hd h (fun δ => bK (𝕜 := ℝ) (τ' (k :: δ))) (fun _ => bK_real_mem01 _)
    have hnum_le1 : ‖(1 : ℂ) - fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (τ' (k :: δ)))‖ ≤ 1 := by
      rw [hnum_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hnum01.2])]
      linarith [hnum01.1]
    refine ⟨(differentiableOn_const _).div ((differentiableOn_const 1).sub (hchild_diff k))
      (fun w hw h0 => by
        change (1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) = 0 at h0
        have := hden_ch k w hw; rw [h0, norm_zero] at this; linarith),
      fun w hw => ⟨?_, ?_⟩⟩
    · unfold hK
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ch k w hw))]
      linarith [hden_ch k w hw]
    · set a : ℂ := 1 - fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (τ' (k :: δ)))
      set d1 : ℂ := 1 - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w)
      set d0 : ℂ := ((1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℝ) : ℂ)
      have hd1_lb : (1 / 10 : ℝ) ≤ ‖d1‖ := hden_ch k w hw
      have hd1_ne : d1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hd1_lb; linarith
      have hd0_ne : d0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(hreal_ch k).2])
      have hdiff_eq : hK (𝕜 := ℂ) h (fun γ => F γ w) τ' k - (hK (𝕜 := ℝ) h x τ' k : ℂ) =
          a * (fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)) /
            (d1 * d0) := by
        have hr0 : (hK (𝕜 := ℝ) h x τ' k : ℂ) = a / d0 := by
          simp only [hK, a, d0, hnum_eq]; push_cast; rfl
        rw [hr0]; unfold hK
        change a / d1 - a / d0 = _
        have hsub : d0 - d1 = fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) -
            (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ) := by
          simp only [d0, d1]; push_cast; ring
        rw [← hsub]; field_simp [hd1_ne, hd0_ne]
      rw [hdiff_eq, norm_div, norm_mul, norm_mul]
      have hd0_norm : (1 / 5 : ℝ) ≤ ‖d0‖ := by
        have hpos : 0 < 1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) := by linarith [(hreal_ch k).2]
        dsimp only [d0]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        linarith [(hreal_ch k).2]
      have hden_prod : (1 / 50 : ℝ) ≤ ‖d1‖ * ‖d0‖ := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      have hnum_b : ‖a‖ * ‖fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) -
          (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)‖ ≤ η :=
        (mul_le_of_le_one_left (norm_nonneg _) hnum_le1).trans (hchild_pert k w hw)
      calc ‖a‖ * ‖fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) w) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ)) : ℂ)‖
          ≤ 50 * η * (1 / 50) := by linarith
        _ ≤ 50 * η * (‖d1‖ * ‖d0‖) := mul_le_mul_of_nonneg_left hden_prod (by positivity)
  have hden2_lb : ∀ w ∈ U,
      (1 / 10 : ℝ) ≤ ‖(1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)) +
        fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) *
          ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k‖ := by
    intro w hw
    set tv := fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)
    set xv := fullV (𝕜 := ℝ) (h + 1) x
    set Pc := ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k
    set Pr : ℝ := ∏ k : Fin (n + 1), hK (𝕜 := ℝ) h x (Function.update τ s true) k
    have hPr_nn : 0 ≤ Pr := prod_nonneg fun k _ =>
      (abs_hK_real_le hd h x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩) _ k).1
    have hPr_le : Pr ≤ (5 : ℝ) ^ (n + 1) := by
      calc Pr ≤ ∏ _k : Fin (n + 1), (5 : ℝ) :=
            prod_le_prod₀ (fun k _ => (abs_hK_real_le hd h x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩) _ k).1)
              (fun k _ => (abs_hK_real_le hd h x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩) _ k).2)
        _ = (5 : ℝ) ^ (n + 1) := by simp
    have hPdiff : ‖Pc - (Pr : ℂ)‖ ≤ 1 / 40 := by
      have h1 : (Pr : ℂ) = ∏ k : Fin (n + 1), (hK (𝕜 := ℝ) h x (Function.update τ s true) k : ℂ) := by
        simp only [Pr, Complex.ofReal_prod]
      rw [h1]
      have hprod := norm_prod_sub_prod_le (univ : Finset (Fin (n + 1)))
        (fun k => hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k)
        (fun k => (hK (𝕜 := ℝ) h x (Function.update τ s true) k : ℂ))
        (M := 6) (δ := 50 * η) (by norm_num) (by positivity)
        (fun k _ => by
          have hk0 := abs_hK_real_le hd h x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩)
            (Function.update τ s true) k
          have hdk := ((hhK_props (Function.update τ s true) k).2 w hw).2
          have htri : hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k =
              (hK (𝕜 := ℝ) h x (Function.update τ s true) k : ℂ) +
              (hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k -
                (hK (𝕜 := ℝ) h x (Function.update τ s true) k : ℂ)) := by ring
          rw [htri]
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0.1]
          linarith [hk0.2, hdk, hη_2000])
        (fun k _ => by
          have hk0 := abs_hK_real_le hd h x (fun γ hγ => ⟨(hF γ hγ).2.1, (hF γ hγ).2.2.1⟩)
            (Function.update τ s true) k
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0.1]; linarith [hk0.2])
        (fun k _ => ((hhK_props (Function.update τ s true) k).2 w hw).2)
      simp only [card_univ, Fintype.card_fin] at hprod
      have hsimp : ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) * (50 * η) = 1 / 40 := by
        unfold η
        have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (6 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]; norm_num
      linarith
    have hD0 : (1 / 5 : ℝ) ≤ (1 - xv) + xv * Pr := by
      have : 0 ≤ xv * Pr := mul_nonneg hreal_fv.1 hPr_nn
      linarith [hreal_fv.2]
    have htv_le : ‖tv‖ ≤ 1 := by
      have htri : tv = (xv : ℂ) + (tv - (xv : ℂ)) := by ring
      rw [htri]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal_fv.1]
      linarith [hreal_fv.2, hfull_pert w hw, hη_2000]
    have hDdiff : ‖((1 - tv) + tv * Pc) - (((1 - xv) + xv * Pr : ℝ) : ℂ)‖ ≤ 1 / 20 := by
      have heq : ((1 - tv) + tv * Pc) - (((1 - xv) + xv * Pr : ℝ) : ℂ) =
          -(tv - (xv : ℂ)) + (tv - (xv : ℂ)) * (Pr : ℂ) + tv * (Pc - (Pr : ℂ)) := by
        push_cast; ring
      rw [heq]
      have h1 : ‖-(tv - (xv : ℂ))‖ ≤ η := by rw [norm_neg]; exact hfull_pert w hw
      have h2 : ‖(tv - (xv : ℂ)) * (Pr : ℂ)‖ ≤ 1 / 2000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPr_nn]
        have h56 : (5 : ℝ) ^ (n + 1) ≤ (6 : ℝ) ^ (n + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hη5 : η * (5 : ℝ) ^ (n + 1) ≤ 1 / 2000 := by
          unfold η
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) * (5 : ℝ) ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) :=
            mul_le_mul (by linarith) h56 (by positivity) (by positivity)
          linarith
        exact (mul_le_mul (hfull_pert w hw) hPr_le hPr_nn hη_pos.le).trans hη5
      have h3 : ‖tv * (Pc - (Pr : ℂ))‖ ≤ 1 / 40 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) htv_le).trans hPdiff
      exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans (by linarith [hη_2000]))
    have hD0_norm : ‖(((1 - xv) + xv * Pr : ℝ) : ℂ)‖ = (1 - xv) + xv * Pr := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hsub := norm_sub_norm_le (((1 - xv) + xv * Pr : ℝ) : ℂ) ((1 - tv) + tv * Pc)
    rw [hD0_norm, norm_sub_rev] at hsub
    linarith
  have hnum_diff : DifferentiableOn ℂ (fun w =>
      -(fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) * (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)) /
        (1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) w))) *
      ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (fun γ => F γ w) τ k) U := by
    refine ((hfull_diff.mul ((differentiableOn_const 1).sub hfull_diff)).div
      ((differentiableOn_const 1).sub (hchild_diff j))
      (fun w hw h0 => by
        change (1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) w) = 0 at h0
        have := hden_ch j w hw; rw [h0, norm_zero] at this; linarith)).neg.mul ?_
    exact DifferentiableOn.fun_finsetProd fun k _ => (hhK_props τ k).1
  have hden_diff : DifferentiableOn ℂ (fun w =>
      (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)) +
      fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) *
        ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k) U :=
    ((differentiableOn_const 1).sub hfull_diff).add
      (hfull_diff.mul (DifferentiableOn.fun_finsetProd fun k _ => (hhK_props (Function.update τ s true) k).1))
  refine ⟨hnum_diff.div hden_diff (fun w hw h0 => by
    change (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)) +
      fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) *
        ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ w) (Function.update τ s true) k = 0 at h0
    have := hden2_lb w hw; rw [h0, norm_zero] at this; linarith),
    fun w hw => ?_⟩
  unfold k2F
  rw [norm_div, norm_mul, norm_neg, norm_div, norm_mul]
  have hfv_le : ‖fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ ≤ 2 := by
    have htri : fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) =
        (fullV (𝕜 := ℝ) (h + 1) x : ℂ) +
        (fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) - (fullV (𝕜 := ℝ) (h + 1) x : ℂ)) := by ring
    rw [htri]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal_fv.1]
    linarith [hreal_fv.2, hfull_pert w hw, hη_2000]
  have h1fv_le : ‖1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ ≤ 2 := by
    have htri : (1 : ℂ) - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) =
        ((1 - fullV (𝕜 := ℝ) (h + 1) x : ℝ) : ℂ) -
        (fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w) - (fullV (𝕜 := ℝ) (h + 1) x : ℂ)) := by push_cast; ring
    rw [htri]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hreal_fv.2])]
    linarith [hreal_fv.1, hfull_pert w hw, hη_2000]
  have hprod_lt : ‖∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (fun γ => F γ w) τ k‖ ≤
      (10 : ℝ) ^ (n + 1) := by
    rw [norm_prod]
    calc _ ≤ ∏ _k ∈ univ.filter (· < j), (10 : ℝ) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => ((hhK_props τ k).2 w hw).1)
      _ = (10 : ℝ) ^ (univ.filter (· < j)).card := by rw [prod_const]
      _ ≤ (10 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num)
          ((card_le_card (filter_subset _ _)).trans (by simp))
  have hfrac1 : ‖fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ *
      ‖1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ /
      ‖1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) w)‖ ≤ 40 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ch j w hw))]
    have h4 : ‖fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ *
        ‖1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ ≤ 4 :=
      (mul_le_mul hfv_le h1fv_le (norm_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [hden_ch j w hw]
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden2_lb w hw))]
  have hnum_bd : ‖fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ *
      ‖1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ w)‖ /
      ‖1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) w)‖ *
      ‖∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (fun γ => F γ w) τ k‖ ≤ 40 * (10 : ℝ) ^ (n + 1) :=
    mul_le_mul hfrac1 hprod_lt (norm_nonneg _) (by norm_num)
  have hden2 := hden2_lb w hw
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (n + 1)]

lemma blkA_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} :
    ∀ (k : ℕ), k ≤ L → ∀ {U : Set ℂ} (F : Pos n → ℂ → ℂ) (x : Pos n → ℝ),
      (∀ γ, γ.length = k → DifferentiableOn ℂ (F γ) U ∧
        0 ≤ x γ ∧ x γ ≤ 4 / 5 ∧ ∀ w ∈ U, ‖F γ w - (x γ : ℂ)‖ ≤ diskDelta (n + 1) L) →
      ∀ (τ : Pos n → Bool) (s : Pos n),
        DifferentiableOn ℂ (fun w => blkA (𝕜 := ℂ) k (fun γ => F γ w) τ s) U ∧
        ∀ w ∈ U, ‖blkA (𝕜 := ℂ) k (fun γ => F γ w) τ s‖ ≤ (400 * (10 : ℝ) ^ (n + 1)) ^ k
  | 0, _, _, _, _, _, _, s => by
      cases s with
      | nil => simp [blkA, differentiableOn_const]
      | cons _ _ => simp [blkA, differentiableOn_const]
  | k + 1, hkL, U, F, x, hF, τ, [] => by
      refine ⟨differentiableOn_const _, fun _ _ => ?_⟩
      simp only [blkA, norm_zero]; positivity
  | k + 1, hkL, U, F, x, hF, τ, j :: s' => by
      have h1 := hK_k2F_disk hd k hkL F x hF τ j (j :: s')
      have h2 := blkA_disk_props hd k (by omega) (fun γ => F (j :: γ)) (fun γ => x (j :: γ))
        (fun γ hγ => hF (j :: γ) (by simp [hγ])) (fun γ => τ (j :: γ)) s'
      refine ⟨h1.1.mul h2.1, fun w hw => ?_⟩
      rw [blkA, norm_mul, pow_succ']
      exact mul_le_mul (h1.2 w hw) (h2.2 w hw) (norm_nonneg _) (by positivity)

lemma z4bA_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (hok : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) {r : Pos n} (hr : isRegOf L b T0 stopped r = true) (s : Pos n) :
    DifferentiableOn ℂ (fun w => SCShort.z4bA L b T0 stopped st ov σu σ w r s)
      (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
      ‖SCShort.z4bA L b T0 stopped st ov σu σ w r s‖ ≤ (400 * (10 : ℝ) ^ (n + 1)) ^ L := by
  unfold SCShort.z4bA
  by_cases hp : parS σu σ r = true
  · simp only [if_pos hp]
    exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; positivity⟩
  · simp only [if_neg hp]
    have hov01 : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1 :=
      fun a pa h => ⟨(hov a pa h).1, (hov a pa h).2.trans (by norm_num)⟩
    exact blkA_disk_props hd L le_rfl
      (fun γ w => SCShort.z4f L b T0 stopped st ov σ w (r ++ γ))
      (fun γ => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ γ))
      (fun γ hγ => ⟨(z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ γ)).1,
        (z4f0_shell_le_four_fifths hd T0 stopped st hok ov hov σ (T0.mx + 1) hr γ hγ).1,
        (z4f0_shell_le_four_fifths hd T0 stopped st hok ov hov σ (T0.mx + 1) hr γ hγ).2,
        (z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ γ)).2⟩)
      (fun γ => σ (r ++ γ)) s

private lemma differentiableOn_poisC {n : ℕ} {S : Finset (Pos n)} {U : Set ℂ}
    (W : hcΩ (tG n) S → ℂ → ℂ) (hW : ∀ J, DifferentiableOn ℂ (W J) U)
    (I : Finset (Pos n)) (z : Pos n) :
    DifferentiableOn ℂ (fun w => poisC (𝕜 := ℂ) (fun J => W J w) I z) U := by
  let solver := (poissonSolve (𝕜 := ℂ) (hcWt (tG n) S (fun _ => lamc (n + 1)))
    (hcAgree (tG n) S) S).toContinuousLinearMap
  let eval (K : Finset (Pos n)) : (hcΩ (tG n) S → ℂ) →L[ℂ] ℂ :=
    if hK : K ∈ indepSets (tG n) S then ContinuousLinearMap.proj (R := ℂ) ⟨K, hK⟩ else 0
  let Lmap : (hcΩ (tG n) S → ℂ) →L[ℂ] ℂ :=
    (eval (insert z (I.erase z)) - eval (I.erase z)).comp solver
  have heq : (fun w => poisC (𝕜 := ℂ) (fun J => W J w) I z) = fun w => Lmap (fun J => W J w) := by
    funext w
    simp only [Lmap, solver, eval, ContinuousLinearMap.comp_apply, sub_apply,
      LinearMap.coe_toContinuousLinearMap', poisC, gExt]
    congr 1 <;> (split_ifs <;> rfl)
  rw [heq]
  have hpi : DifferentiableOn ℂ (fun w (J : hcΩ (tG n) S) => W J w) U :=
    differentiableOn_pi.mpr hW
  exact Lmap.differentiable.comp_differentiableOn hpi

lemma z4bC_disk_props {n : ℕ} (hd : 2 ≤ n + 1) {L b B : ℕ} (hLB : L ≤ B) (T0 : PTree n)
    (stopped st : Pos n → Bool) (hok : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) {r : Pos n} (hr : isRegOf L b T0 stopped r = true) (γ : Pos n) :
    DifferentiableOn ℂ (fun w => SCShort.z4bC L b T0 stopped st ov σu σ w r γ)
      (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
      ‖SCShort.z4bC L b T0 stopped st ov σu σ w r γ‖ ≤ projCCplx (n + 1) L B := by
  unfold SCShort.z4bC
  by_cases hp : parS σu σ r = true
  · simp only [if_pos hp]
    exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; exact projCCplx_nonneg _ _ _⟩
  · simp only [if_neg hp]
    have hov01 : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1 :=
      fun a pa h => ⟨(hov a pa h).1, (hov a pa h).2.trans (by norm_num)⟩
    have hδ0 : 0 ≤ diskDelta (n + 1) L := (diskDelta_pos hd L).le
    have hδ_le1 : diskDelta (n + 1) L ≤ 1 := diskDelta_le_one hd L
    have hδ_full : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L ≤
        1 / (16 * ((n + 1 : ℕ) : ℝ)) := diskDelta_full_le hd L
    have hF : ∀ u, DifferentiableOn ℂ (fun w => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L),
          ‖SCShort.z4f L b T0 stopped st ov σ w (r ++ u)‖ ≤ 2 := fun u => by
      have hp' := z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)
      have h01 := z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)
      refine ⟨hp'.1, fun w hw => ?_⟩
      unfold SCShort.z4f
      have htri : SCShort.z4fAux L b T0 stopped st ov σ w (T0.mx + 1) (r ++ u) =
          (z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u) : ℂ) +
          (SCShort.z4fAux L b T0 stopped st ov σ w (T0.mx + 1) (r ++ u) -
            (z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u) : ℂ)) := by ring
      rw [htri]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1]
      linarith [h01.2, hp'.2 w hw, hδ_le1]
    have hA := fun s => blkA_disk_props hd L le_rfl
      (fun u w => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
      (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u))
      (fun u hu => ⟨(z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).1,
        (z4f0_shell_le_four_fifths hd T0 stopped st hok ov hov σ (T0.mx + 1) hr u hu).1,
        (z4f0_shell_le_four_fifths hd T0 stopped st hok ov hov σ (T0.mx + 1) hr u hu).2,
        (z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).2⟩)
      (fun u => σ (r ++ u)) s
    have hfull_diff : DifferentiableOn ℂ
        (fun w => fullV (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)))
        (Metric.ball (0 : ℂ) (2 * diskRad (n + 1) L)) :=
      fullV_differentiableOn hd L
        (fun u w => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
        (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u))
        (diskDelta (n + 1) L) hδ0 hδ_full
        (fun u _ => ⟨(z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).1,
          (z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).1,
          (z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).2,
          (z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).2⟩)
    constructor
    · unfold blkC
      refine differentiableOn_poisC (fun J w => blkW (𝕜 := ℂ) L
        (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)) (fun u => σ (r ++ u)) J.1) ?_ _ γ
      intro J
      unfold blkW
      refine (hfull_diff.sub (differentiableOn_const _)).sub ?_
      refine DifferentiableOn.fun_sum fun s _ => ?_
      exact (hA s).1.mul (((hF s).1.mul (differentiableOn_const _)).sub (differentiableOn_const _))
    · intro w hw
      have hS : (blkFree L (fun u => σ (r ++ u))).card ≤ (n + 1) ^ B :=
        ((card_le_card (filter_subset _ _)).trans (Nat.le_of_succ_le (card_nodes_full_le hd L))).trans
          (Nat.pow_le_pow_right (by omega) hLB)
      have hPC := hc_poissonConst_explicit (𝕜 := ℂ) (tG n) hd hS
      set Wb : ℝ := 3 + ((n + 1 : ℕ) : ℝ) ^ L * (400 * (10 : ℝ) ^ (n + 1)) ^ L * 3
      have hWb : 0 ≤ Wb := by positivity
      have hW_bd : ∀ J : hcΩ (tG n) (blkFree L (fun u => σ (r ++ u))),
          ‖blkW (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
            (fun u => σ (r ++ u)) J.1‖ ≤ Wb := by
        intro J
        unfold blkW
        have hfull_bd : ‖fullV (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))‖ ≤ 2 := by
          have hpert := fullV_complex_perturb hd L
            (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
            (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u))
            (diskDelta (n + 1) L) hδ0 hδ_full
            (fun u _ => ⟨(z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).1,
              (z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).2,
              (z4fAux_disk_props hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u)).2 w hw⟩)
          have h01 := fullV_real_mem01 hd L
            (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u))
            (fun u => z4f0_mem01 hd L b T0 stopped st ov hov01 σ (T0.mx + 1) (r ++ u))
          have htri : fullV (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)) =
              (fullV (𝕜 := ℝ) L (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u)) : ℂ) +
              (fullV (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)) -
                (fullV (𝕜 := ℝ) L (fun u => z4f0 L b T0 stopped st ov σ (T0.mx + 1) (r ++ u)) : ℂ)) := by ring
          rw [htri]
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1]
          have h16 : (1 : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) := by
            have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
            linarith
          have hle1 : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L ≤ 1 :=
            hδ_full.trans ((div_le_one (by positivity)).mpr h16)
          linarith [h01.2]
        have hbK_le : ∀ x : Bool, ‖bK (𝕜 := ℂ) x‖ ≤ 1 ∧ ‖(1 : ℂ) - bK (𝕜 := ℂ) x‖ ≤ 1 := fun x => by
          cases x <;> simp [bK]
        have h1 : ‖fullV (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)) -
            bK (𝕜 := ℂ) (blkSpin L (fun u => σ (r ++ u)) J.1 [])‖ ≤ 3 :=
          (norm_sub_le _ _).trans (by linarith [hfull_bd, (hbK_le (blkSpin L (fun u => σ (r ++ u)) J.1 [])).1])
        have h2 : ‖∑ s ∈ SC.Proj.leaves (PTree.full L : PTree n),
            blkA (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u)) (fun u => σ (r ++ u)) s *
              (SCShort.z4f L b T0 stopped st ov σ w (r ++ s) *
                (1 - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)) -
                bK (𝕜 := ℂ) (σ (r ++ s)))‖ ≤
            ((n + 1 : ℕ) : ℝ) ^ L * (400 * (10 : ℝ) ^ (n + 1)) ^ L * 3 := by
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ _s ∈ SC.Proj.leaves (PTree.full L : PTree n),
                (400 * (10 : ℝ) ^ (n + 1)) ^ L * 3 := by
                refine sum_le_sum fun s _ => ?_
                rw [norm_mul]
                have hy : ‖SCShort.z4f L b T0 stopped st ov σ w (r ++ s) *
                    (1 - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)) -
                    bK (𝕜 := ℂ) (σ (r ++ s))‖ ≤ 3 := by
                  refine (norm_sub_le _ _).trans ?_
                  rw [norm_mul]
                  have hprod_le : ‖SCShort.z4f L b T0 stopped st ov σ w (r ++ s)‖ *
                      ‖(1 : ℂ) - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)‖ ≤ 2 :=
                    (mul_le_of_le_one_right (norm_nonneg _) (hbK_le _).2).trans ((hF s).2 w hw)
                  linarith [hprod_le, (hbK_le (σ (r ++ s))).1]
                exact mul_le_mul ((hA s).2 w hw) hy (norm_nonneg _) (by positivity)
            _ = ((SC.Proj.leaves (PTree.full L : PTree n)).card : ℝ) *
                ((400 * (10 : ℝ) ^ (n + 1)) ^ L * 3) := by rw [sum_const, nsmul_eq_mul]
            _ = ((n + 1 : ℕ) : ℝ) ^ L * (400 * (10 : ℝ) ^ (n + 1)) ^ L * 3 := by
                rw [card_leaves_full]; push_cast; ring
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have hWn : ‖(fun J : hcΩ (tG n) (blkFree L (fun u => σ (r ++ u))) =>
          blkW (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
            (fun u => σ (r ++ u)) J.1)‖ ≤ Wb :=
        (pi_norm_le_iff_of_nonneg hWb).2 hW_bd
      set gSol := poissonSolve (𝕜 := ℂ)
        (hcWt (tG n) (blkFree L (fun u => σ (r ++ u))) (fun _ => lamc (n + 1)))
        (hcAgree (tG n) (blkFree L (fun u => σ (r ++ u)))) (blkFree L (fun u => σ (r ++ u)))
        (fun J => blkW (𝕜 := ℂ) L (fun u => SCShort.z4f L b T0 stopped st ov σ w (r ++ u))
          (fun u => σ (r ++ u)) J.1)
      have hg : ‖gSol‖ ≤ (1 + 2 * (((n + 1) ^ B : ℕ) : ℝ)) *
          (5 * ((n + 1 : ℕ) : ℝ)) ^ (2 * (n + 1) ^ B) * Wb :=
        (norm_poissonSolve_le _ _ _ _).trans (mul_le_mul hPC hWn (norm_nonneg _) (by positivity))
      have hgExt : ∀ K, ‖gExt (tG n) gSol K‖ ≤
          (1 + 2 * (((n + 1) ^ B : ℕ) : ℝ)) * (5 * ((n + 1 : ℕ) : ℝ)) ^ (2 * (n + 1) ^ B) * Wb := by
        intro K; unfold gExt
        split_ifs with hK
        · exact (norm_le_pi_norm gSol ⟨K, hK⟩).trans hg
        · rw [norm_zero]; positivity
      have hcast : (((n + 1) ^ B : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ B := by push_cast; rfl
      rw [hcast] at hgExt
      change ‖gExt (tG n) gSol (insert γ ((blkOcc L (fun u => σ (r ++ u))).erase γ)) -
        gExt (tG n) gSol ((blkOcc L (fun u => σ (r ++ u))).erase γ)‖ ≤ projCCplx (n + 1) L B
      have h1 := hgExt (insert γ ((blkOcc L (fun u => σ (r ++ u))).erase γ))
      have h2 := hgExt ((blkOcc L (fun u => σ (r ++ u))).erase γ)
      unfold projCCplx
      exact (norm_sub_le _ _).trans (by linarith)

end ComplexBlock

end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk
end
