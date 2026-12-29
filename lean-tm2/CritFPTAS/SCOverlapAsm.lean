import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCArmsN_a2_low
import CritFPTAS.SCTransportN_resid

/-!
# SC-OVERLAP (obligation `scoverlap`): proved helpers, bridges, and assemblies (sorry-free)

* log-moment helpers on a finite probability space (adapted copies of `SCBatches.sum_mu_exp_pos'`,
  `logMGF_mono_supp`, `logMGF_add_const`, `SCBatchesBasic.lean`; not imported);
* `logE_jensen_le`: convexity of `exp` over a finite average (overlap.md:125, the scale sum);
* `poly_le_rpow`: `(1+s)^k ≤ M d^{ηs}` (overlap.md:125 "absorbing the polynomial reciprocal weights");
* review #5 bridge lemmas (**PROVED**): `yrow_eq_rowObs_full`, `mrow_eq_rowObs_fwd`,
  `mrow_eq_rowObs_fwd_hcMu`, `gm_eq_of_empty`, `gm_adj_ext`, `ret_rsc_of_dy`;
* sub-split assemblies (**PROVED**): `cutSide_of` (`[CUT]` from its 5 sub-nodes),
  `coefCertFor_of_half` (`ε0 ≤ 1/2` to all `ε0 > 0`), `coef_of` (`[COEF]` from its sub-nodes);
* `p13For_of` (**PROVED**): `D2Stmt` and `DomFor` give `P13For` (overlap.md:125);
* `p13_of` (**PROVED**): the target from [COEF], [D2], [D7].

Reused: `SCArms.sum_inv_sq_le`; `SCPositive.hcMu_nonneg`, `hcMu_sum_one`; `CritFPTAS.lamc_pos`;
`SCTransport.resolv_basic_proof`, `resolv_identity_proof`;
Mathlib `ConvexOn.map_sum_le`, `convexOn_exp`, `Real.pow_div_factorial_le_exp`,
`Finset.sum_fiberwise_of_maps_to`, `Real.rpow_def_of_pos`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCOverlap

/-! ## Log-moment helpers -/

section logE

variable {Ω : Type*} [Fintype Ω]

lemma sum_mu_exp_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) :
    0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset Ω), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      rcases mul_eq_zero.1 (hz ω hω) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    rw [hμ1] at this; exact one_ne_zero this

/-- Monotonicity of `log E e^F` in `F` on the support. -/
lemma logE_mono_supp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← hp]; simp

/-- `log E e^{a+F} = a + log E e^F`. -/
lemma logE_add_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (a : ℝ)
    (F : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (a + F ω)) = a + Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  have e : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [Real.exp_add]; ring
  rw [e, Real.log_mul (Real.exp_pos a).ne' (sum_mu_exp_pos hμ hμ1 F).ne', Real.log_exp]

/-- **Convexity over a finite average** (overlap.md:125): if every `log E e^{g_s} ≤ K` and the
weights `α_s ≥ 0` sum to one, then `log E e^{Σ_s α_s g_s} ≤ K`. -/
lemma logE_jensen_le {κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (S : Finset κ) (α : κ → ℝ) (hα0 : ∀ s ∈ S, 0 ≤ α s) (hα1 : ∑ s ∈ S, α s = 1)
    (g : κ → Ω → ℝ) (K : ℝ) (hg : ∀ s ∈ S, Real.log (∑ ω, μ ω * Real.exp (g s ω)) ≤ K) :
    Real.log (∑ ω, μ ω * Real.exp (∑ s ∈ S, α s * g s ω)) ≤ K := by
  have hpt : ∀ ω, Real.exp (∑ s ∈ S, α s * g s ω) ≤ ∑ s ∈ S, α s * Real.exp (g s ω) := by
    intro ω
    have := (convexOn_exp).map_sum_le (t := S) (w := α) (p := fun s => g s ω) hα0 hα1
      (fun s _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hE : ∀ s ∈ S, ∑ ω, μ ω * Real.exp (g s ω) ≤ Real.exp K := fun s hs =>
    (Real.log_le_iff_le_exp (sum_mu_exp_pos hμ hμ1 _)).1 (hg s hs)
  have hsum : ∑ ω, μ ω * Real.exp (∑ s ∈ S, α s * g s ω) ≤ Real.exp K := by
    calc ∑ ω, μ ω * Real.exp (∑ s ∈ S, α s * g s ω)
        ≤ ∑ ω, μ ω * ∑ s ∈ S, α s * Real.exp (g s ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ ω)
      _ = ∑ s ∈ S, α s * ∑ ω, μ ω * Real.exp (g s ω) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ s ∈ S, α s * Real.exp K :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hE s hs) (hα0 s hs)
      _ = Real.exp K := by rw [← Finset.sum_mul, hα1, one_mul]
  exact (Real.log_le_iff_le_exp (sum_mu_exp_pos hμ hμ1 _)).2 hsum

end logE

/-! ## Polynomials against exponentials -/

/-- `(1+s)^k ≤ M d^{ηs}` for `d > 1`, `η > 0` (from `x^k/k! ≤ e^x` at `x = η log d (1+s)`). -/
lemma poly_le_rpow {d : ℝ} (hd : 1 < d) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℕ, (1 + (s : ℝ)) ^ k ≤ M * d ^ (η * (s : ℝ)) := by
  have hL : 0 < Real.log d := Real.log_pos hd
  set a : ℝ := η * Real.log d with ha
  have ha0 : 0 < a := mul_pos hη hL
  refine ⟨(k.factorial : ℝ) * Real.exp a / a ^ k, by positivity, fun s => ?_⟩
  have hs0 : (0 : ℝ) ≤ 1 + s := by positivity
  have hx : 0 ≤ a * (1 + s) := mul_nonneg ha0.le hs0
  have hf := Real.pow_div_factorial_le_exp (a * (1 + s)) hx k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hak : 0 < a ^ k := pow_pos ha0 k
  have e1 : Real.exp (a * (1 + s)) = Real.exp a * d ^ (η * (s : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; congr 1; rw [ha]; ring
  rw [e1, mul_pow, div_le_iff₀ hfac] at hf
  rw [div_mul_eq_mul_div, le_div_iff₀ hak]
  nlinarith [hf, Real.exp_pos a, Real.rpow_pos_of_pos (show (0 : ℝ) < d by linarith) (η * (s : ℝ))]

/-! ## The assembly of (P13) -/

section asm

/-- **(P13) from (D2) and the domination** (overlap.md:125: "Apply (D2) and choose the exponent in
`𝓑_ε` smaller than half the exponent allowed there. Hölder with weights proportional to
`(1+s)^{-2}` sums the scale bounds … The resulting log moment is bounded by `CΣ_AV`"). The
weighted average over scales is handled by convexity of `exp` (`logE_jensen_le`), which needs only
the uniform bound `sup_s (1+s)^C d^{-ξs} < ∞`. **PROVED.** -/
theorem p13For_of {d : ℕ} (hd : 2 ≤ d) (hD2 : D2Stmt d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {P : SCBatches.HBProv d} (hDom : DomFor d lamLo P) : P13For d lamLo P := by
  intro Kth Cb δ mult Kb Ccut hKth hCb hδ hKb
  obtain ⟨c0s, hc0s, H1⟩ := hDom Kth Cb δ mult Kb Ccut hKth hCb hδ hKb
  refine ⟨c0s, hc0s, fun c0 hc0 hc0' K => ?_⟩
  obtain ⟨R0s, H2⟩ := H1 c0 hc0 hc0' K
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  obtain ⟨c3, C3, Cbias, ω, Kt, hc3, hCbias, hω, hKt, H3⟩ := H2 R0 hR0
  obtain ⟨ε2, ξ, hε2, hξ, HD2⟩ := hD2 c3 C3 Cbias ω Kt hc3 hCbias hω hKt
  obtain ⟨C, Cw, Cp, hC, hCw, H4⟩ := H3 (ε2 / 2) (by positivity)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨M2, hM2, hpoly2⟩ := poly_le_rpow hd1 2 (half_pos hε2)
  obtain ⟨M3, hM3, hpoly3⟩ := poly_le_rpow hd1 Cp hξ
  set L : ℝ := 2 * C * M2 with hLdef
  have hL : 0 ≤ L := by positivity
  obtain ⟨CL, hCL, HL⟩ := HD2 Cw L hCw hL
  refine ⟨1, C + CL * C * M3, one_pos, by positivity, ?_⟩
  intro V _ _ G _ hdeg sl Pth lam O W Gm ι _ _ a x pre n Vi T hBat hRet hTR hVac hNone
  obtain ⟨N, tst, wt, hB0, hwt, hok, hscale, hroot, hdom⟩ :=
    H4 V G hdeg sl Pth lam O W Gm ι a x pre n Vi T hBat hRet hTR hVac hNone
  set μ := SCProb.hcMu G lam with hμdef
  set B := ∑ i, SCCutsPre.Vc G d W (x i) with hBdef
  have hlc := lamc_pos hd
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hBat.lam_ok v with h | h
    · rw [h]
    · linarith [h.1]
  have hsub : SCPositive.IsSubcrit d lam := fun v => ⟨hlam0 v, by
    rcases hBat.lam_ok v with h | h
    · rw [h]; exact hlc.le
    · exact h.2⟩
  have hμ0 : ∀ σ, 0 ≤ μ σ := SCPositive.hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, μ σ = 1 := SCPositive.hcMu_sum_one G hlam0
  -- the failed-test sum, grouped by scales
  set f : Fin N → (V → Bool) → ℝ := fun t σ => tfail μ (tst t) σ with hfdef
  have hf0 : ∀ t σ, 0 ≤ f t σ := fun t σ => by
    simp only [hfdef, tfail]; split_ifs <;> norm_num
  set Sc : Finset ℕ := univ.image (fun t => (tst t).sc) with hScdef
  set Y : ℕ → (V → Bool) → ℝ := fun s σ =>
    ∑ t ∈ univ.filter (fun t => (tst t).sc = s), wt t * f t σ with hYdef
  have hY0 : ∀ s σ, 0 ≤ Y s σ := fun s σ =>
    Finset.sum_nonneg fun t _ => mul_nonneg (hwt t) (hf0 t σ)
  set Φ : (V → Bool) → ℝ := fun σ =>
    C * ∑ t, wt t * (d : ℝ) ^ (ε2 / 2 * ((tst t).sc : ℝ)) * f t σ with hΦdef
  have hΦ : ∀ σ, Φ σ = ∑ s ∈ Sc, C * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * Y s σ := by
    intro σ
    simp only [hΦdef, hYdef, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Sc) (g := fun t => (tst t).sc)
      (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => ?_
    have hts : (tst t).sc = s := (Finset.mem_filter.1 ht).2
    rw [hts]; ring
  -- step 1: the domination and the constant
  have step1 : SCPositive.logMGF μ
      (fun σ => 1 * Xsum G d sl P lam c0 K R0 W O a x T σ) ≤ C * B +
        Real.log (∑ σ, μ σ * Real.exp (Φ σ)) := by
    unfold SCPositive.logMGF
    rw [← logE_add_const hμ0 hμ1]
    refine logE_mono_supp hμ0 hμ1 fun σ hσ => ?_
    rw [one_mul]
    exact hdom σ hσ
  -- step 2: each scale by (D2)
  have hscaleK : ∀ s ∈ Sc, Real.log (∑ σ, μ σ * Real.exp (L * (d : ℝ) ^ (ε2 * (s : ℝ)) *
      Y s σ)) ≤ CL * C * M3 * B := by
    intro s _
    have hD := HL V G hdeg lam hsub (Fin N) tst wt (univ.filter (fun t => (tst t).sc = s)) s
      (fun t ht => ⟨(Finset.mem_filter.1 ht).2, hok t⟩) hwt (fun v => hroot s v)
    have hD' : Real.log (∑ σ, μ σ * Real.exp (L * (d : ℝ) ^ (ε2 * (s : ℝ)) * Y s σ)) ≤
        CL * (d : ℝ) ^ (-(ξ * s)) * ∑ t ∈ univ.filter (fun t => (tst t).sc = s), wt t := hD
    have hW := hscale s
    have hdξ : 0 ≤ (d : ℝ) ^ (-(ξ * s)) := Real.rpow_nonneg hd0.le _
    have hpw : (1 + (s : ℝ)) ^ Cp * (d : ℝ) ^ (-(ξ * s)) ≤ M3 := by
      have h3 := hpoly3 s
      have hpos : 0 < (d : ℝ) ^ (ξ * (s : ℝ)) := Real.rpow_pos_of_pos hd0 _
      rw [Real.rpow_neg hd0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
      exact h3
    calc _ ≤ CL * (d : ℝ) ^ (-(ξ * s)) * ∑ t ∈ univ.filter (fun t => (tst t).sc = s), wt t := hD'
      _ ≤ CL * (d : ℝ) ^ (-(ξ * s)) * (C * (1 + (s : ℝ)) ^ Cp * B) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hCL hdξ)
      _ = CL * C * ((1 + (s : ℝ)) ^ Cp * (d : ℝ) ^ (-(ξ * s))) * B := by ring
      _ ≤ CL * C * M3 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact mul_le_mul_of_nonneg_left hpw (mul_nonneg hCL hC)
  -- step 3: the average over scales
  have step3 : Real.log (∑ σ, μ σ * Real.exp (Φ σ)) ≤ CL * C * M3 * B := by
    rcases Sc.eq_empty_or_nonempty with hSc | hSc
    · have hΦ0 : ∀ σ, Φ σ = 0 := fun σ => by rw [hΦ σ, hSc, Finset.sum_empty]
      simp only [hΦ0, Real.exp_zero, mul_one, hμ1, Real.log_one]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCL hC) hM3.le) hB0
    · set Z : ℝ := ∑ s ∈ Sc, (((s : ℝ) + 1) ^ 2)⁻¹ with hZdef
      have hZpos : 0 < Z := Finset.sum_pos (fun s _ => by positivity) hSc
      have hZ2 : Z ≤ 2 := by
        have hsub' : Sc ⊆ range (Sc.sup id + 1) := fun s hs =>
          Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs))
        calc Z ≤ ∑ s ∈ range (Sc.sup id + 1), (((s : ℝ) + 1) ^ 2)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun s _ _ => by positivity)
          _ ≤ 2 - 2 / (((Sc.sup id + 1 : ℕ) : ℝ) + 1) := SCArms.sum_inv_sq_le _
          _ ≤ 2 := by
              have : (0 : ℝ) ≤ 2 / (((Sc.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
              linarith
      set α : ℕ → ℝ := fun s => (((s : ℝ) + 1) ^ 2)⁻¹ / Z with hαdef
      set g : ℕ → (V → Bool) → ℝ := fun s σ =>
        Z * ((s : ℝ) + 1) ^ 2 * (C * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * Y s σ) with hgdef
      have hα0 : ∀ s ∈ Sc, 0 ≤ α s := fun s _ => by positivity
      have hα1 : ∑ s ∈ Sc, α s = 1 := by
        simp only [hαdef]; rw [← Finset.sum_div, div_self hZpos.ne']
      have hΦg : ∀ σ, Φ σ = ∑ s ∈ Sc, α s * g s σ := fun σ => by
        rw [hΦ σ]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hαdef, hgdef]
        field_simp
      have hgL : ∀ s ∈ Sc, ∀ σ, g s σ ≤ L * (d : ℝ) ^ (ε2 * (s : ℝ)) * Y s σ := by
        intro s _ σ
        have h2 := hpoly2 s
        have hsplit : (d : ℝ) ^ (ε2 * (s : ℝ)) =
            (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) := by
          rw [← Real.rpow_add hd0]; congr 1; ring
        have hds : 0 ≤ (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) := Real.rpow_nonneg hd0.le _
        have hYs := hY0 s σ
        have h2' : ((s : ℝ) + 1) ^ 2 ≤ M2 * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) := by
          rw [add_comm]; exact h2
        simp only [hgdef, hLdef, hsplit]
        have hA : Z * ((s : ℝ) + 1) ^ 2 ≤ 2 * (M2 * (d : ℝ) ^ (ε2 / 2 * (s : ℝ))) :=
          mul_le_mul hZ2 h2' (by positivity) (by norm_num)
        have hB' : 0 ≤ C * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * Y s σ :=
          mul_nonneg (mul_nonneg hC hds) hYs
        calc Z * ((s : ℝ) + 1) ^ 2 * (C * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * Y s σ)
            ≤ 2 * (M2 * (d : ℝ) ^ (ε2 / 2 * (s : ℝ))) *
                (C * (d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * Y s σ) :=
              mul_le_mul_of_nonneg_right hA hB'
          _ = 2 * C * M2 * ((d : ℝ) ^ (ε2 / 2 * (s : ℝ)) * (d : ℝ) ^ (ε2 / 2 * (s : ℝ))) *
                Y s σ := by ring
      have hgK : ∀ s ∈ Sc, Real.log (∑ σ, μ σ * Real.exp (g s σ)) ≤ CL * C * M3 * B :=
        fun s hs => (logE_mono_supp hμ0 hμ1 fun σ _ => hgL s hs σ).trans (hscaleK s hs)
      have := logE_jensen_le hμ0 hμ1 Sc α hα0 hα1 g _ hgK
      simpa only [hΦg] using this
  calc SCPositive.logMGF μ (fun σ => 1 * Xsum G d sl P lam c0 K R0 W O a x T σ)
      ≤ C * B + Real.log (∑ σ, μ σ * Real.exp (Φ σ)) := step1
    _ ≤ C * B + CL * C * M3 * B := by linarith
    _ = (C + CL * C * M3) * B := by ring

/-- **The target from the nodes** (assembly): [COEF] gives the provider and its certificate,
[D7] the domination, [D2] the scale bounds. **PROVED.** -/
theorem p13_of {d : ℕ} (hd : 2 ≤ d) (hCoef : CoefStmt d) (hD2 : D2Stmt d) (hD7 : D7Stmt d) :
    P13OvStmt d := by
  intro lamLo hlo
  obtain ⟨ρ, hρ, H⟩ := hCoef lamLo hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨CH, hCH, P, hv, hc⟩ := H b hb hbρ
  exact ⟨CH, hCH, P, hv, p13For_of hd hD2 hlo (hD7 lamLo P hlo hc)⟩

end asm

/-! ## Consumer and cut-bridge lemmas (statement review #5, PROVED) -/

section bridges

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Full cut (`pre = none`): `Yrow` equals the `(P9)`/`(P14)` observable `rowObs` pointwise, with
the row's predecessor at root slot `k` (`cuts.md:10`, review #5). -/
theorem yrow_eq_rowObs_full {d : ℕ} (μ : (V → Bool) → ℝ) (T : SCCutsPre.Cut V d) (a x : V)
    (k : Fin (d + 1)) (hroot : T.lab [] = x) (hk : T.lab [k] = a) :
    SCCutsPre.Yrow μ a x = SCCutsPre.rowObs T (SCCutsPre.sRow μ a x) (-1)
      (fun j => if j = k then -(SCCutsPre.sRow μ a x) else 0) := by
  funext σ
  unfold SCCutsPre.Yrow SCCutsPre.rowObs
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hroot, hk]
  ring

/-- Forward cut (`pre = some a`): `Mrow` equals `Mcut` of `rowObs` when `a` is `μ`-a.s. vacant
(`cuts.md:24`, review #5). -/
theorem mrow_eq_rowObs_fwd {d : ℕ} (μ : (V → Bool) → ℝ) (T : SCCutsPre.Cut V d) (a x : V)
    (hroot : T.lab [] = x) (hvac : ∀ τ : V → Bool, τ a = true → μ τ = 0) :
    SCCutsPre.Mrow μ a x T = SCCutsPre.Mcut μ T
      (SCCutsPre.rowObs T (SCCutsPre.sRow μ a x) (-1) (fun _ => 0)) := by
  funext σ
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with h
  · by_cases ha : τ a = true
    · rw [hvac τ ha]; simp
    · have : SCCutsPre.occB a τ = 0 := by simp [SCCutsPre.occB, ha]
      unfold SCCutsPre.Yrow SCCutsPre.rowObs
      rw [this, hroot]
      simp only [sub_zero, mul_one, zero_mul, Finset.sum_const_zero, add_zero]
      ring
  · rfl

/-- Hard-core specialization of `mrow_eq_rowObs_fwd`: pivot activity `lam a = 0` forces `μ`-a.s.
vacancy, linking `Mrow` to `Mcut (rowObs …)` for `(P3)` (`cuts.md:24`, review #5). -/
theorem mrow_eq_rowObs_fwd_hcMu {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ)
    (T : SCCutsPre.Cut V d) (a x : V) (hroot : T.lab [] = x) (hvac : lam a = 0) :
    SCCutsPre.Mrow (SCProb.hcMu G lam) a x T = SCCutsPre.Mcut (SCProb.hcMu G lam) T
      (SCCutsPre.rowObs T (SCCutsPre.sRow (SCProb.hcMu G lam) a x) (-1) (fun _ => 0)) := by
  refine mrow_eq_rowObs_fwd (SCProb.hcMu G lam) T a x hroot fun τ hτ => ?_
  have ha : a ∈ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτ]
  have hw : SCProb.hcWeight G lam τ = 0 := by
    unfold SCProb.hcWeight
    split_ifs with hind
    · exact Finset.prod_eq_zero ha hvac
    · rfl
  unfold SCProb.hcMu
  rw [hw, zero_div]

/-- `(P2)` ambient-graph instantiation: with `O = ∅`, `TRow.gm_le` and `TRow.gm_adj` force `Gm = G`
(review #5). -/
theorem gm_eq_of_empty (G Gm : SimpleGraph V) (x : V) (hle : Gm ≤ G)
    (hadj : ∀ u v, G.Adj u v → v ∉ (∅ : Finset V) → (u ∉ (∅ : Finset V) ∨ u = x) → Gm.Adj u v) :
    Gm = G := by
  ext u v
  exact ⟨fun h => hle h, fun h => hadj u v h (Finset.notMem_empty _) (Or.inl (Finset.notMem_empty _))⟩

/-- `(P3)` ambient-graph instantiation: `Gm = exG G P`, `O = P ∪ X`, `x ∈ X` satisfies
`TRow.gm_adj` (`cuts.md:62`, review #5). -/
theorem gm_adj_ext (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (x : V)
    (hx : x ∈ SCCutsPre.exRoots G P) :
    ∀ u v, G.Adj u v → v ∉ (P.toFinset ∪ SCCutsPre.exRoots G P) →
      (u ∉ (P.toFinset ∪ SCCutsPre.exRoots G P) ∨ u = x) → (Walks.exG G P.toFinset).Adj u v := by
  intro u v huv hv hu
  have hxP : x ∉ P.toFinset := by
    unfold SCCutsPre.exRoots at hx; exact (Finset.mem_sdiff.1 hx).2
  refine ⟨huv, ?_, fun h => hv (Finset.mem_union_left _ h)⟩
  rcases hu with hu | rfl
  · exact fun h => hu (Finset.mem_union_left _ h)
  · exact hxP

/-- Own-scale retention from tested-scale retention (`cuts.md:118`, review #5): for `0 < c0 ≤ 1`,
`0 < Vc(x)` and `rx(x) ≤ n`, `Rsc(x) ≤ dyScale n`, and `Hset` decreases in `s`, so retention at
`dyScale n` implies retention at `Rsc(x)`. -/
theorem ret_rsc_of_dy {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (Kth c0 : ℝ) (A : Finset V) (W : V → ℝ) (x : V) (n : ℕ)
    (_hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hVc : 0 < SCCutsPre.Vc G d W x) (hrn : SCCutsPre.rx G d W x ≤ n)
    (hret : SCCutsPre.Retained G d Kth A (SCCutsPre.dyScale n) x) :
    x ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W x : ℝ)) A := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hVc1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  have h1v : (1 : ℝ) ≤ 1 / SCCutsPre.Vc G d W x := (one_le_div hVc).2 hVc1
  have hlog0 : 0 ≤ Real.logb d (1 / SCCutsPre.Vc G d W x) := Real.logb_nonneg hd1 h1v
  have hfl : ⌊c0 * Real.logb d (1 / SCCutsPre.Vc G d W x)⌋₊ ≤ n := by
    have h1 : c0 * Real.logb d (1 / SCCutsPre.Vc G d W x) ≤
        Real.logb d (1 / SCCutsPre.Vc G d W x) := by nlinarith
    have h2 : Real.logb d (1 / SCCutsPre.Vc G d W x) ≤ (SCCutsPre.rx G d W x : ℝ) :=
      Nat.le_ceil _
    have h3 : (SCCutsPre.rx G d W x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    exact Nat.floor_le_of_le (by linarith)
  have hRle : SCBatches.Rsc G d c0 W x ≤ SCCutsPre.dyScale n := by
    unfold SCBatches.Rsc SCTransport.scIdx SCCutsPre.dyScale
    exact Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right hfl)
  have hRpos : (0 : ℝ) < (SCBatches.Rsc G d c0 W x : ℝ) := by
    unfold SCBatches.Rsc; positivity
  have hDpos : (0 : ℝ) < (SCCutsPre.dyScale n : ℝ) := by
    unfold SCCutsPre.dyScale; positivity
  set u : ℝ := 1 / (SCCutsPre.dyScale n : ℝ) with hudef
  set s : ℝ := 1 / (SCBatches.Rsc G d c0 W x : ℝ) with hsdef
  have hu : 0 < u := by positivity
  have hs : 0 < s := by positivity
  have hus : u ≤ s := one_div_le_one_div_of_le hRpos (by exact_mod_cast hRle)
  intro hxH
  apply hret
  simp only [SCTransport.Hset, Finset.mem_filter] at hxH ⊢
  refine ⟨hxH.1, lt_of_lt_of_le hxH.2 ?_⟩
  have hid := SCTransport.resolv_identity_proof hd G hdeg hu hs
  obtain ⟨-, hRu0, -⟩ := SCTransport.resolv_basic_proof hd G hdeg hu
  obtain ⟨-, hRs0, -⟩ := SCTransport.resolv_basic_proof hd G hdeg hs
  have hent : ∀ y, SCTransport.resolv G d s x y ≤ SCTransport.resolv G d u x y := fun y => by
    have hdiff : SCTransport.resolv G d u x y - SCTransport.resolv G d s x y =
        (s - u) * ∑ z, SCTransport.resolv G d u x z * SCTransport.resolv G d s z y := by
      have := congrArg (fun M => M x y) hid
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] using this
    have hnn : 0 ≤ (s - u) * ∑ z, SCTransport.resolv G d u x z * SCTransport.resolv G d s z y :=
      mul_nonneg (sub_nonneg.2 hus) (Finset.sum_nonneg fun z _ => mul_nonneg (hRu0 x z) (hRs0 z y))
    linarith
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hent y) ?_
  unfold SCTransport.ind; split_ifs <;> norm_num

end bridges

/-! ## Sub-split assemblies (`cutSide_of`, `coefCertFor_of_half`, `coef_of`; PROVED) -/

section subsplitAsm

/-- `bfac` is monotone in `ε` for `1 ≤ d`. -/
lemma bfac_mono {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) :
    bfac ε₁ μ L σ ≤ bfac ε₂ μ L σ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold bfac
  refine add_le_add le_rfl ?_
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) ih
    · exact Real.rpow_le_rpow_of_exponent_le hd1 (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
    · unfold tfail; split_ifs <;> norm_num

/-- **Assembly of `[CUT]`** (`CutSideStmt`) from its 5 frozen sub-nodes `cut_rp`, `cut_d3`,
`cut_exc`, `cut_bias`, `cut_count`. **PROVED.** -/
theorem cutSide_of {d : ℕ} (hd : 2 ≤ d) (hRp : CutRpStmt d) (hD3 : CutD3Stmt d)
    (hExc : CutExcStmt d) (hBias : CutBiasStmt d) (hCnt : CutCountStmt d) : CutSideStmt d := by
  intro lamLo Cb δ Kb Ccut hlo hCb hδ hKb κ hκ
  obtain ⟨c3, C3, Cbias, Kt, hc3, hCbias, hKt, HBias⟩ :=
    hBias lamLo Cb δ Kb Ccut hlo hCb hδ hKb κ hκ
  refine ⟨c3, C3, Cbias, Kt, hc3, hCbias, hKt, fun ζ ε mult hζ hε => ?_⟩
  obtain ⟨C₀, Crp, hCrp, HRp⟩ := hRp lamLo Kb hlo hKb
  obtain ⟨Cr, hCr, HRp'⟩ := HRp ζ hζ
  obtain ⟨Cd3, hCd3, HD3⟩ := hD3 lamLo Kb C₀ ε hlo hKb hε
  obtain ⟨Cexc, CpExc, hCexc, HExc⟩ := hExc lamLo Cb δ Kb Ccut hlo hCb hδ hKb κ hκ
  obtain ⟨Ccnt, CpCnt, hCcnt, HCnt⟩ := hCnt δ Kb Ccut mult hδ hKb
  set C : ℝ := max (Crp * Cr) (max (Crp * Cd3) (max Cexc Ccnt)) with hCdef
  set Cp : ℕ := max CpExc CpCnt with hCpdef
  have hC0 : 0 ≤ C := le_max_of_le_left (mul_nonneg hCrp hCr)
  have hC_rp : Crp * Cr ≤ C := le_max_left _ _
  have hC_d3 : Crp * Cd3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_exc : Cexc ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_cnt : Ccnt ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, Cp, hC0, ?_⟩
  intro V _ _ G _ hdeg lam O W Gm ι _ _ a x pre n Vi T hRow hmult hTR hVac hNone
  refine ⟨fun i lf σ => Crp * cutRpW lam (x i) (T i) C₀ lf σ,
    fun i => cutExc G d O W κ (pre i) (x i) (T i),
    fun i lf => cutTstList Kb (T i) lf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `Exc i ⊆ (T i).P`
    intro i lf hlf
    classical
    unfold cutExc at hlf
    exact (Finset.mem_filter.1 hlf).1
  · -- (2) `|flipDiff| ≤ Σ Ls`
    intro i σ hσ z
    exact (HRp' V G hdeg lam O (a i) (x i) (pre i) (T i) (hRow i).lam_ok (hRow i).crit
      (hRow i).dart (hTR i).adm.cut (hTR i).adm.bal (hTR i).pre_ok (hTR i).int_out
      (hVac i) (hNone i)).1 σ hσ z
  · -- (3) rough bound
    intro i lf σ hσ
    have h2 := (HRp' V G hdeg lam O (a i) (x i) (pre i) (T i) (hRow i).lam_ok (hRow i).crit
      (hRow i).dart (hTR i).adm.cut (hTR i).adm.bal (hTR i).pre_ok (hTR i).int_out
      (hVac i) (hNone i)).2 lf σ hσ
    refine ⟨mul_nonneg hCrp h2.1, ?_⟩
    have hdnn : (0 : ℝ) ≤ (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg d) _
    calc Crp * cutRpW lam (x i) (T i) C₀ lf σ
        ≤ Crp * (Cr * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ))) :=
          mul_le_mul_of_nonneg_left h2.2 hCrp
      _ = (Crp * Cr) * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := by ring
      _ ≤ C * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := mul_le_mul_of_nonneg_right hC_rp hdnn
  · -- (4) tested bound off `Exc`
    intro i lf hlf σ hσ
    have hlfP : lf ∈ (T i).P := (Finset.mem_sdiff.1 hlf).1
    have h3 := HD3 V G hdeg lam O (a i) (x i) (pre i) (T i) (hRow i).lam_ok (hRow i).crit
      (hRow i).dart (hTR i).adm.cut (hTR i).adm.bal (hTR i).pre_ok (hTR i).int_out
      (hVac i) (hNone i) lf hlfP σ hσ
    have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ := by
      unfold bfac
      have : 0 ≤ ((cutTstList Kb (T i) lf).map
          (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail (SCProb.hcMu G lam) t σ)).sum := by
        refine List.sum_nonneg fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
        refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) ?_
        unfold tfail; split_ifs <;> norm_num
      linarith
    have hfac0 : 0 ≤ ((d : ℝ)⁻¹) ^ lf.length * bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ :=
      mul_nonneg (by positivity) hbf0
    calc Crp * cutRpW lam (x i) (T i) C₀ lf σ
        ≤ Crp * (Cd3 * ((d : ℝ)⁻¹) ^ lf.length *
            bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ) :=
          mul_le_mul_of_nonneg_left h3 hCrp
      _ = (Crp * Cd3) * (((d : ℝ)⁻¹) ^ lf.length *
            bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ) := by ring
      _ ≤ C * (((d : ℝ)⁻¹) ^ lf.length *
            bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ) :=
          mul_le_mul_of_nonneg_right hC_d3 hfac0
      _ = C * ((d : ℝ)⁻¹) ^ lf.length *
            bfac ε (SCProb.hcMu G lam) (cutTstList Kb (T i) lf) σ := by ring
  · -- (5) admissible tests off `Exc`
    intro i lf hlf t ht
    exact HBias V G hdeg lam O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)
      (hRow i) (hTR i) (hVac i) (hNone i) lf hlf t ht
  · -- (6) per-scale count
    intro i lf s
    have hcnt := HCnt V G hdeg O W Gm ι a x pre n Vi T (hRow i).W_nn hmult hTR
    exact (hcnt.1 i lf s).trans (le_max_right _ _)
  · -- (7) excluded mass
    intro i
    have he := HExc V G hdeg lam O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)
      (hRow i) (hTR i) (hVac i) (hNone i)
    have h1r : (1 : ℝ) ≤ 1 + (SCCutsPre.rx G d W (x i) : ℝ) := by
      have : (0 : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : (1 + (SCCutsPre.rx G d W (x i) : ℝ)) ^ CpExc ≤
        (1 + (SCCutsPre.rx G d W (x i) : ℝ)) ^ Cp :=
      pow_le_pow_right₀ h1r (le_max_left _ _)
    have hVc0 : 0 ≤ SCCutsPre.Vc G d W (x i) := (lt_of_lt_of_le (hTR i).vi_pos (hTR i).vi_le).le
    have hd0 : (0 : ℝ) ≤ (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W (x i) : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg d) _
    calc ∑ lf ∈ cutExc G d O W κ (pre i) (x i) (T i), ((d : ℝ)⁻¹) ^ lf.length
        ≤ Cexc * (1 + (SCCutsPre.rx G d W (x i) : ℝ)) ^ CpExc *
            (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W (x i) : ℝ)) * SCCutsPre.Vc G d W (x i) := he
      _ ≤ C * (1 + (SCCutsPre.rx G d W (x i) : ℝ)) ^ Cp *
            (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W (x i) : ℝ)) * SCCutsPre.Vc G d W (x i) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd0) hVc0
          exact mul_le_mul hC_exc hpow (by positivity) hC0
  · -- (8) cut-side reversal count
    intro v s r
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      have hcnt := HCnt V G hdeg O W Gm ι a x pre n Vi T (hRow i0).W_nn hmult hTR
      have hsub : ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
          ∑ lf ∈ ((T i).P \ cutExc G d O W κ (pre i) (x i) (T i)).filter
              (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
            ((d : ℝ)⁻¹) ^ lf.length ≤
          ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
            ∑ lf ∈ (T i).P.filter
                (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
              ((d : ℝ)⁻¹) ^ lf.length := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (fun lf hlf => by
            simp only [Finset.mem_filter, Finset.mem_sdiff] at hlf ⊢
            exact ⟨hlf.1.1, hlf.2⟩) (fun _ _ _ => by positivity)
      have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith
      calc _ ≤ _ := hsub
        _ ≤ Ccnt * (1 + (r : ℝ)) ^ CpCnt := hcnt.2.1 v s r
        _ ≤ C * (1 + (r : ℝ)) ^ Cp :=
            mul_le_mul hC_cnt (pow_le_pow_right₀ h1r (le_max_right _ _)) (by positivity) hC0
    · have : IsEmpty ι := not_nonempty_iff.1 hne
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]
      exact mul_nonneg hC0 (by positivity)
  · -- (9) per-label leaf mass
    intro i z
    have hcnt := HCnt V G hdeg O W Gm ι a x pre n Vi T (hRow i).W_nn hmult hTR
    have hdnn : (0 : ℝ) ≤ (d : ℝ) ^ (-((SCCutsPre.rx G d W (x i) : ℝ) / 2)) :=
      Real.rpow_nonneg (Nat.cast_nonneg d) _
    exact (hcnt.2.2 i z).trans (mul_le_mul_of_nonneg_right hC_cnt hdnn)

/-- Upgrade `CoefCertHalfFor` (`0 < ε0 ≤ 1/2`) to full `CoefCertFor` (all `0 < ε0`) by rescaling
each occurrence to `wk := rd`, `jj := 0`, `pr' := pr * d^{-(2 - ε0') * jj}` (statement review #6).
**PROVED.** -/
theorem coefCertFor_of_half {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {P : SCBatches.HBProv d}
    (hH : CoefCertHalfFor d lamLo P) : CoefCertFor d lamLo P := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  intro Kth Cb mult hKth hCb
  obtain ⟨c0s, hc0s, H1⟩ := hH Kth Cb mult hKth hCb
  refine ⟨c0s, hc0s, fun c0 hc0 hc0' K => ?_⟩
  obtain ⟨R0s, H2⟩ := H1 c0 hc0 hc0' K
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  obtain ⟨Cs, c3, C3, Cbias, Kt, hCs, hc3, hCbias, hKt, H3⟩ := H2 R0 hR0
  refine ⟨Cs, c3, C3, Cbias, Kt, hCs, hc3, hCbias, hKt, fun ε0 ζ ε hε0 hζ hε hεle => ?_⟩
  set ε0' : ℝ := min ε0 (1 / 2) with hε0'def
  have hε0'0 : 0 < ε0' := lt_min hε0 (by norm_num)
  have hε0'h : ε0' ≤ 1 / 2 := min_le_right _ _
  have hε0'le : ε0' ≤ ε0 := min_le_left _ _
  set ζ' : ℝ := min ζ (ε0' / 2) with hζ'def
  have hζ'0 : 0 < ζ' := lt_min hζ (half_pos hε0'0)
  have hζ'le : ζ' ≤ ζ := min_le_left _ _
  have hζ'h : 2 * ζ' ≤ ε0' := by have := min_le_right ζ (ε0' / 2); linarith
  set ε' : ℝ := min ε ε0' with hε'def
  have hε'0 : 0 < ε' := lt_min hε hε0'0
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'le0 : ε' ≤ ε0' := min_le_right _ _
  obtain ⟨C, Cp, hC, H4⟩ := H3 ε0' ζ' ε' hε0'0 hε0'h hζ'0 hε'0 hε'le0
  refine ⟨C, Cp, hC, ?_⟩
  intro V _ _ G _ hdeg sl Pth lam O W ι _ _ a x hBat hRet
  obtain ⟨N, oc, rw, hdec, hwalk, hrough, htest, htok, hsc, hins, hrev⟩ :=
    H4 V G hdeg sl Pth lam O W ι a x hBat hRet
  let oc' : Fin N → Occ V d := fun o =>
    ⟨(oc o).rd, 0, (oc o).rd,
      (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)), (oc o).tl, (oc o).e⟩
  have hlen_eq : ∀ o, ((oc o).wk.length : ℝ) - 1 =
      (((oc o).rd.length : ℝ) - 1) + 2 * ((oc o).jj : ℝ) := fun o => by
    have h1 := (hwalk o).2.2.1
    have h2 : ((oc o).rd.length : ℝ) + 2 * ((oc o).jj : ℝ) = ((oc o).wk.length : ℝ) := by
      exact_mod_cast h1
    linarith
  have hrd1 : ∀ o, (1 : ℝ) ≤ ((oc o).rd.length : ℝ) := fun o => by
    have hmem := Walks.mem_pfrom.1 (hwalk o).1
    have hne : (oc o).rd ≠ [] := by intro h; rw [h] at hmem; simp at hmem
    have : 1 ≤ (oc o).rd.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  have hwt_eq : ∀ o, (oc' o).pr * (d : ℝ) ^ (-(((oc' o).wk.length : ℝ) - 1) + ε0 * ((oc' o).jj : ℝ)) =
      (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0' * ((oc o).jj : ℝ)) := fun o => by
    show (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) *
        (d : ℝ) ^ (-(((oc o).rd.length : ℝ) - 1) + ε0 * ((0 : ℕ) : ℝ)) = _
    rw [mul_assoc, ← Real.rpow_add hd0, hlen_eq o]
    congr 2; simp only [Nat.cast_zero, mul_zero, add_zero]; ring
  refine ⟨N, oc', rw, hdec, ?_, ?_, ?_, htok, hsc, ?_, ?_⟩
  · -- walk / length / pr
    intro o
    have hw := hwalk o
    refine ⟨hw.1, hw.2.1, by simp [oc'], ?_, mul_nonneg hw.2.2.2.2 (Real.rpow_nonneg hd0.le _)⟩
    have hle : ((oc o).rd.length : ℝ) ≤ ((oc o).wk.length : ℝ) := by
      have : (oc o).rd.length ≤ (oc o).wk.length := by omega
      exact_mod_cast this
    exact hle.trans hw.2.2.2.1
  · -- rough bound
    intro o σ hσ
    have hr := hrough o σ hσ
    have hpr0 := (hwalk o).2.2.2.2
    have hjj0 : (0 : ℝ) ≤ ((oc o).jj : ℝ) := Nat.cast_nonneg _
    have hrd0 : (0 : ℝ) ≤ ((oc o).rd.length : ℝ) - 1 := by linarith [hrd1 o]
    have hsplit : (d : ℝ) ^ (-(1 - ζ') * (((oc o).wk.length : ℝ) - 1)) =
        (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) *
          (d : ℝ) ^ (-(1 - ζ') * (((oc o).rd.length : ℝ) - 1)) *
          (d : ℝ) ^ ((2 * ζ' - ε0') * ((oc o).jj : ℝ)) := by
      rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, hlen_eq o]; congr 1; ring
    have hle1 : (d : ℝ) ^ ((2 * ζ' - ε0') * ((oc o).jj : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero (d : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hjj0)
    have hle2 : (d : ℝ) ^ (-(1 - ζ') * (((oc o).rd.length : ℝ) - 1)) ≤
        (d : ℝ) ^ (-(1 - ζ) * (((oc o).rd.length : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (mul_le_mul_of_nonneg_right (by linarith) hrd0)
    show |(oc o).e σ| ≤ (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
        (d : ℝ) ^ (-(1 - ζ) * (((oc o).rd.length : ℝ) - 1))
    calc |(oc o).e σ|
        ≤ (oc o).pr * C * (d : ℝ) ^ (-(1 - ζ') * (((oc o).wk.length : ℝ) - 1)) := hr
      _ = (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
            ((d : ℝ) ^ (-(1 - ζ') * (((oc o).rd.length : ℝ) - 1)) *
              (d : ℝ) ^ ((2 * ζ' - ε0') * ((oc o).jj : ℝ))) := by rw [hsplit]; ring
      _ ≤ (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
            ((d : ℝ) ^ (-(1 - ζ) * (((oc o).rd.length : ℝ) - 1)) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hle2 hle1
            (Real.rpow_nonneg hd0.le _) (Real.rpow_nonneg hd0.le _))
            (mul_nonneg (mul_nonneg hpr0 (Real.rpow_nonneg hd0.le _)) hC)
      _ = _ := by ring
  · -- tested bound
    intro o σ hσ
    have ht := htest o σ hσ
    have hpr0 := (hwalk o).2.2.2.2
    have hjj0 : (0 : ℝ) ≤ ((oc o).jj : ℝ) := Nat.cast_nonneg _
    have hsplit : (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε' * ((oc o).jj : ℝ)) =
        (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) *
          (d : ℝ) ^ (-(((oc o).rd.length : ℝ) - 1)) *
          (d : ℝ) ^ ((ε' - ε0') * ((oc o).jj : ℝ)) := by
      rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, hlen_eq o]; congr 1; ring
    have hle1 : (d : ℝ) ^ ((ε' - ε0') * ((oc o).jj : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero (d : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hjj0)
    have hbf : bfac ε' (SCProb.hcMu G lam) (oc o).tl σ ≤
        bfac ε (SCProb.hcMu G lam) (oc o).tl σ :=
      bfac_mono (by omega) hε'le _ _ _
    have hbf0 : 0 ≤ bfac ε' (SCProb.hcMu G lam) (oc o).tl σ := by
      unfold bfac
      have : 0 ≤ ((oc o).tl.map
          (fun t => (d : ℝ) ^ (ε' * (t.sc : ℝ)) * tfail (SCProb.hcMu G lam) t σ)).sum := by
        refine List.sum_nonneg fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
        refine mul_nonneg (Real.rpow_nonneg hd0.le _) ?_
        unfold tfail; split_ifs <;> norm_num
      linarith
    show |(oc o).e σ| ≤ (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
        (d : ℝ) ^ (-(((oc o).rd.length : ℝ) - 1) + ε * ((0 : ℕ) : ℝ)) *
          bfac ε (SCProb.hcMu G lam) (oc o).tl σ
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc |(oc o).e σ|
        ≤ (oc o).pr * C * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε' * ((oc o).jj : ℝ)) *
            bfac ε' (SCProb.hcMu G lam) (oc o).tl σ := ht
      _ = (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
            (d : ℝ) ^ (-(((oc o).rd.length : ℝ) - 1)) *
            ((d : ℝ) ^ ((ε' - ε0') * ((oc o).jj : ℝ)) *
              bfac ε' (SCProb.hcMu G lam) (oc o).tl σ) := by rw [hsplit]; ring
      _ ≤ (oc o).pr * (d : ℝ) ^ (-(2 - ε0') * ((oc o).jj : ℝ)) * C *
            (d : ℝ) ^ (-(((oc o).rd.length : ℝ) - 1)) *
            (1 * bfac ε (SCProb.hcMu G lam) (oc o).tl σ) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hle1 hbf hbf0 zero_le_one)
            (mul_nonneg (mul_nonneg (mul_nonneg hpr0 (Real.rpow_nonneg hd0.le _)) hC)
              (Real.rpow_nonneg hd0.le _))
      _ = _ := by ring
  · -- insertion count
    intro i γ
    have e : ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc' o).rd = γ),
        (oc' o).pr * (d : ℝ) ^ (-(((oc' o).wk.length : ℝ) - 1) + ε0 * ((oc' o).jj : ℝ)) =
        ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ),
          (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0' * ((oc o).jj : ℝ)) :=
      Finset.sum_congr rfl fun o _ => hwt_eq o
    rw [e]; exact hins i γ
  · -- reversal count
    intro v s r
    have e : ∑ o ∈ univ.filter (fun o => SCCutsPre.rx G d W (x (rw o)) = r ∧
          ∃ t ∈ (oc' o).tl, t.sc = s ∧ t.hd = v),
        (oc' o).pr * (d : ℝ) ^ (-(((oc' o).wk.length : ℝ) - 1) + ε0 * ((oc' o).jj : ℝ)) =
        ∑ o ∈ univ.filter (fun o => SCCutsPre.rx G d W (x (rw o)) = r ∧
          ∃ t ∈ (oc o).tl, t.sc = s ∧ t.hd = v),
          (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0' * ((oc o).jj : ℝ)) :=
      Finset.sum_congr rfl fun o _ => hwt_eq o
    rw [e]
    refine (hrev v s r).trans ?_
    have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    have hpow : (d : ℝ) ^ (ε0' * Cs * ((r : ℝ) + 1)) ≤ (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hd1
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε0'le hCs) hr1)
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (by positivity))

/-- **Assembly of `[COEF]`** (`CoefStmt`) from `D4ProvStmt`, `CoefJ11Stmt`, and `CoefOccStmt`
(through `coefCertFor_of_half`). **PROVED.** -/
theorem coef_of {d : ℕ} (hd : 2 ≤ d) (hD4 : D4ProvStmt d) (hJ11 : CoefJ11Stmt d)
    (hOcc : CoefOccStmt d) : CoefStmt d := by
  intro lamLo hlo
  obtain ⟨ρ, hρ, H⟩ := hD4 lamLo hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨CH, hCH, P, hv, hd4⟩ := H b hb hbρ
  exact ⟨CH, hCH, P, hv, coefCertFor_of_half hd (hOcc lamLo P hlo (hJ11 lamLo P hlo hd4))⟩

end subsplitAsm

end CritFPTAS.SCOverlap
