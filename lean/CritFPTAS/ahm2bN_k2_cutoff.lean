import CritFPTAS.ahm2bDefs

/-!
# ahm2b node `k2_cutoff` (K2-CUT, S3)

Frozen statement: `AHRDNodes.lean:111` (`CritFPTAS.AH.k2_cutoff`, v1: inner `(ε ξ Ccap : ℝ)`);
design report `formalization/reports/AHM2-design.md` §6 (hints), §11.3–§11.4.  `may_assume`: none.

Source (`proof/combination.md:120–126`): "For any fixed `C₁`, the following two cutoffs together
change this combination in live norm by at most `e^{-C₁ L_s}`, for some constants `C₂, C₃`
depending only on the fixed parameters. 1. Retain costs (orders in `z`) through `C₂ L_s`,
evaluating at `z = 1`. 2. Use a common linear combination of Taylor coefficients in `v` at zero
through `C₃ L_s`, with sum of absolute multipliers at most `e^{O(L_s)}`."  The coefficient `[u^α]`
is extracted first by Cauchy's estimate in the three original variables `u` on the polydisc of
radius `ρ` of (B25) (`combination.md:14–17`).

## Proof

In the weighted `ℓ²` space `EuclideanSpace ℂ (Word d t)` of the live words at level `t`, scaled by
`√liveMass` (`AHVasm.wvec`), put `F_k(v) := wvec liveMass (w ↦ ∑_ρ postW(w,ρ) Φv(w,ρ,α,k,v))`.

1. **Cauchy in `u`** (`k2_cauchy3`, three applications of `AHCutoff.norm_poly_coeff_le`, the
   pattern of `AHM1Gen.va_cauchy2`): K-BD (`RDHyps.kbd`) bounds the `u`-polynomial
   `∑_{α'} u^{α'} ∑_k z^k F_k(v)[α']` by `C_B(2n+2)^{C_B}e^{C_B T}` on `|u_i| = ρ`, hence
   `‖∑_{k ≤ degZ} z^k F_k(v)‖ ≤ ρ^{-|α|} C_B(2n+2)^{C_B}e^{C_B T}` for `|z| ≤ e^ν`, `v ∈ tube`
   (for `α` outside the degree box the left side is `0` by `RDHyps.deg`).
2. **The two cutoffs** (`AHCutoff.two_cutoffs`, with `ν = K.ν`, `r = K.rv`, `U = 𝓜.dom` from
   `RDHyps.hol`, `ξ = e^{−DL}`); the bound is `≤ e^{A L}` with
   `A = 3C_B + C_B C_T + 1 + C_d|log ρ| + |D|` (`ahm2bDefs.poly_exp_le`,
   `AHM1Gen.va_pow_le_exp_abs_log`), so the orders `N_z = N_v = ⌈K₀(1+A)L⌉` are admissible
   (`AHM1Gen.va_log_max_le`).
3. **Identification**: `iteratedDeriv` commutes with the finite sums defining `F_k` (Mathlib
   `iteratedDeriv_fun_sum`, `iteratedDeriv_smul_const`; `Φv` is `C^∞` at `0` by
   `DifferentiableOn.contDiffOn` on the open `𝓜.dom`), so the interpolated vector is
   `wvec liveMass (w ↦ ∑_{k,β} lam · phiLet w α k β)`; K-ID (`RDHyps.kid`) identifies
   `∑_k F_k(1)` with `coefFn α` on live words; orders `k > degZ` vanish (`RDHyps.deg`).
4. **Real parts**: `(Re z)² ≤ ‖z‖²` word by word gives the `levelNormSq` bound.

`RDHyps` fields used: `kid`, `kbd`, `hol`, `deg` only (`ε`, `ξ`, `Ccap` and the other fields are
not used: the statement quantifies them as dummies).

Reused: `CritFPTAS.AH.two_cutoffs`, `norm_poly_coeff_le` (AHCutoff); `CritFPTAS.AH.wvec`,
`norm_wvec_sq`, `wvec_sum` (AHVasm); `CritFPTAS.AH.va_log_max_le`, `va_pow_le_exp_abs_log`
(AHM1Gen); `CritFPTAS.AH.poly_exp_le`, `levFn_self` (ahm2bDefs); `CritFPTAS.AH.levelNormSq_eq`,
`liveMass_nonneg` (AHAssembly); `CritFPTAS.AH.one_le_scaleL` (AHReadTable); Mathlib
`iteratedDeriv_fun_sum`, `iteratedDeriv_smul_const`, `iteratedDeriv_fun_const_zero` (by `simp`),
`DifferentiableOn.contDiffOn`, `ContDiffOn.contDiffAt`, `ContDiffAt.sum`, `ContDiffAt.smul_const`,
`DifferentiableOn.fun_sum`, `DifferentiableOn.smul_const`, `Complex.abs_re_le_norm`,
`Complex.re_sum`, `Complex.re_ofReal_mul`, `Finset.sum_product`, `Finset.sum_comm`,
`Finset.sum_subset`, `Nat.le_ceil`.
-/

namespace CritFPTAS.AH.N

open Finset

section WL2

variable {Ω : Type}

/-- Sums of `wvec` vectors (all coefficients `1`; `AHVasm.wvec_sum`). -/
theorem k2_wvec_sum1 {ι : Type*} (s : Finset ι) (μ : Ω → ℝ) (u : ι → Ω → ℂ) :
    ∑ i ∈ s, wvec μ (u i) = wvec μ (fun ω => ∑ i ∈ s, u i ω) := by
  simpa using wvec_sum s μ (fun _ => (1 : ℂ)) u

/-- Scalar multiples of `wvec` vectors. -/
theorem k2_wvec_smul (μ : Ω → ℝ) (a : ℂ) (u : Ω → ℂ) :
    a • wvec μ u = wvec μ (fun ω => a * u ω) := by
  simpa using wvec_sum ({()} : Finset Unit) μ (fun _ => a) (fun _ => u)

/-- Differences of `wvec` vectors. -/
theorem k2_wvec_sub (μ : Ω → ℝ) (u u' : Ω → ℂ) :
    wvec μ u - wvec μ u' = wvec μ (fun ω => u ω - u' ω) := by
  ext ω
  simp only [wvec, PiLp.toLp_apply, WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-- The `wvec` of the zero family is `0`. -/
theorem k2_wvec_zero (μ : Ω → ℝ) : wvec μ (fun _ => (0 : ℂ)) = 0 := by
  ext ω
  simp [wvec]

/-- Expansion of `wvec` in the scaled unit vectors `wvec μ 1_{·=w}`, with an inner finite sum. -/
theorem k2_wvec_expand [Fintype Ω] [DecidableEq Ω] {ι : Type*} [Fintype ι] (μ : Ω → ℝ)
    (g c : Ω → ι → ℂ) :
    ∑ w, ∑ i, g w i • (c w i • wvec μ (fun ω => if ω = w then 1 else 0)) =
      wvec μ (fun w => ∑ i, c w i * g w i) := by
  have h1 : ∀ w, ∑ i, g w i • (c w i • wvec μ (fun ω => if ω = w then (1 : ℂ) else 0)) =
      (∑ i, c w i * g w i) • wvec μ (fun ω => if ω = w then 1 else 0) := by
    intro w
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun w _ => h1 w, wvec_sum]
  congr 1
  funext ω
  simp [mul_ite, Finset.sum_ite_eq]

end WL2

/-- **Cauchy's estimate in three variables** (vector-valued; `AHCutoff.norm_poly_coeff_le` three
times, the pattern of `AHM1Gen.va_cauchy2`): if `‖∑_{α ∈ box} u^α • c_α‖ ≤ B` on the torus
`|u_0| = |u_1| = |u_2| = r`, then `‖c_α‖ ≤ B / r^{|α|}` for `α` in the box. -/
theorem k2_cauchy3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : ℕ)
    (cc : ℕ × ℕ × ℕ → E) {r B : ℝ} (hr : 0 < r)
    (hB : ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ = r) →
      ‖∑ α ∈ boxU D, (u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2) • cc α‖ ≤ B)
    {α : ℕ × ℕ × ℕ} (hα : α ∈ boxU D) :
    ‖cc α‖ ≤ B / r ^ (α.1 + α.2.1 + α.2.2) := by
  obtain ⟨a, b, e⟩ := α
  simp only [boxU, mem_product, mem_range] at hα
  obtain ⟨ha, hb, he⟩ := hα
  have hsum : ∀ u : Fin 3 → ℂ, ∑ α ∈ boxU D, (u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2) • cc α =
      ∑ a' ∈ range (D + 1), u 0 ^ a' • ∑ b' ∈ range (D + 1), u 1 ^ b' •
        ∑ e' ∈ range (D + 1), u 2 ^ e' • cc (a', b', e') := by
    intro u
    simp only [boxU, Finset.sum_product, Finset.smul_sum, mul_smul]
  have h1 : ∀ x y : ℂ, ‖x‖ = r → ‖y‖ = r →
      ‖∑ b' ∈ range (D + 1), x ^ b' • ∑ e' ∈ range (D + 1), y ^ e' • cc (a, b', e')‖ ≤
        B / r ^ a := by
    intro x y hx hy
    refine norm_poly_coeff_le D (fun a' => ∑ b' ∈ range (D + 1), x ^ b' •
      ∑ e' ∈ range (D + 1), y ^ e' • cc (a', b', e')) hr (fun z hz => ?_) a (by omega)
    have := hB ![z, x, y] (by intro i; fin_cases i <;> simp [hz, hx, hy])
    rw [hsum] at this
    simpa using this
  have h2 : ∀ y : ℂ, ‖y‖ = r →
      ‖∑ e' ∈ range (D + 1), y ^ e' • cc (a, b, e')‖ ≤ B / r ^ a / r ^ b := by
    intro y hy
    exact norm_poly_coeff_le D (fun b' => ∑ e' ∈ range (D + 1), y ^ e' • cc (a, b', e')) hr
      (fun x hx => h1 x y hx hy) b (by omega)
  have h3 := norm_poly_coeff_le D (fun e' => cc (a, b, e')) hr (fun y hy => h2 y hy) e (by omega)
  calc ‖cc (a, b, e)‖ ≤ B / r ^ a / r ^ b / r ^ e := h3
    _ = B / r ^ (a + b + e) := by rw [pow_add, pow_add, div_div, div_div, mul_assoc]

/-- **K2-CUT** (`combination.md:120–126`: "for every `C₁` there are `C₂`, `C₃` and weights
`λ_β ∈ [0,1]` … `‖[u^α]Φ(·,1,1) − ∑_{k ≤ C₂L} ∑_{β ≤ C₃L} λ_β [u^α z^k v^β]Φ‖_{2,live} ≤ e^{−C₁L}`";
design §1.2 S3): from K-ID, K-BD, holomorphy and finite degree (fields of `RDHyps`), Cauchy's
estimate in `u` on the polydisc of radius `ρ` and `AHCutoff.two_cutoffs` (formal) in the live letter
space, the masked coefficient function `coefFn α` of (V8) is approximated by the weighted sum of
the retained conditional coefficients `Re [u^α z^k v^β]Φ^let`, with `k ≤ ⌈C_z L⌉`, `β ≤ ⌈C_v L⌉`,
for every `|α| ≤ C_d L`.  The constants depend only on `K`, `C_T`, `C_d` and the precision. -/
theorem k2_cutoff {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (CT Cd D : ℝ) (hCT : 0 ≤ CT)
    (hCd : 0 ≤ Cd) :
    ∃ (Cz Cv : ℝ) (lam : ℕ → ℕ → ℝ), 0 ≤ Cz ∧ 0 ≤ Cv ∧ (∀ N j, 0 ≤ lam N j ∧ lam N j ≤ 1) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < s → s < 1 / 2 → 0 ≤ T → T ≤ CT * scaleL n s →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
        (P.toTree hd).levelNormSq (fun tt w => coefFn P Qd R Dp rb bexp n T α tt w -
          levFn t (fun w => ∑ k ∈ range (cutL Cz n s + 1), ∑ β ∈ range (cutL Cv n s + 1),
            lam (cutL Cv n s) β * (𝓜.phiLet w α k β).re) tt w) t ≤
          Real.exp (-D * scaleL n s) ^ 2 := by
  classical
  obtain ⟨hρu, hν, hrv, hCB, -⟩ := hK
  obtain ⟨K₀, lam, hK₀, hlam, hcut⟩ := two_cutoffs K.ν K.rv hν hrv
  set A : ℝ := 3 * K.CB + K.CB * CT + 1 + Cd * |Real.log K.ρu| + |D| with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨K₀ * (1 + A), K₀ * (1 + A), lam, by positivity, by positivity, hlam, ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ κ c B 𝓜 ε ξ Ccap hs0 hs1 hT0 hT1 hH α hα
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  set μ : Word d t → ℝ := fun w => liveMass (P.toTree hd) w with hμdef
  have hμ : ∀ w, 0 ≤ μ w := fun w => liveMass_nonneg _ w
  obtain ⟨hUo, hUt, hdiff⟩ := hH.hol
  have h0U : (0 : ℂ) ∈ 𝓜.dom := hUt ⟨0, le_rfl, zero_le_one, by simpa using hrv.le⟩
  -- the vector-valued functions `F_k`
  set ew : Word d t → EuclideanSpace ℂ (Word d t) :=
    fun w => wvec μ (fun ω => if ω = w then 1 else 0) with hew
  set F : ℕ → ℂ → EuclideanSpace ℂ (Word d t) :=
    fun k v => ∑ w, ∑ ρ, 𝓜.Φv w ρ α k v • ((postW Qd w ρ : ℂ) • ew w) with hFdef
  have hFeq : ∀ k v, F k v = wvec μ (fun w => ∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.Φv w ρ α k v) :=
    fun k v => k2_wvec_expand μ _ _
  have hFd : ∀ k, DifferentiableOn ℂ (F k) 𝓜.dom := fun k =>
    DifferentiableOn.fun_sum fun w _ => DifferentiableOn.fun_sum fun ρ _ =>
      (hdiff w ρ α k).smul_const _
  have hΦc : ∀ w ρ k (β : ℕ), ContDiffAt ℂ β (𝓜.Φv w ρ α k) 0 :=
    fun w ρ k β => ((hdiff w ρ α k).contDiffOn hUo).contDiffAt (hUo.mem_nhds h0U)
  have hFderiv : ∀ k β, iteratedDeriv β (F k) 0 =
      ∑ w, ∑ ρ, iteratedDeriv β (𝓜.Φv w ρ α k) 0 • ((postW Qd w ρ : ℂ) • ew w) := by
    intro k β
    rw [show F k = fun v => ∑ w, ∑ ρ, 𝓜.Φv w ρ α k v • ((postW Qd w ρ : ℂ) • ew w) from rfl]
    rw [iteratedDeriv_fun_sum (fun w _ => ContDiffAt.sum fun ρ _ => (hΦc w ρ k β).smul_const _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [iteratedDeriv_fun_sum (fun ρ _ => (hΦc w ρ k β).smul_const _)]
    exact Finset.sum_congr rfl fun ρ _ => iteratedDeriv_smul_const (hΦc w ρ k β) _
  have hTay : ∀ k β, ((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0 =
      wvec μ (fun w => 𝓜.phiLet w α k β) := by
    intro k β
    rw [hFderiv, k2_wvec_expand, k2_wvec_smul]
    congr 1
    funext w
    simp only [RDModel.phiLet, taylorCoef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  -- the `z`-sum at `v = 1` and the interpolated vector
  have hX : ∑ k ∈ range (𝓜.degZ + 1), F k 1 = wvec μ (fun w =>
      ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (𝓜.degZ + 1), 𝓜.Φv w ρ α k 1) := by
    simp_rw [hFeq]
    rw [k2_wvec_sum1]
    congr 1
    funext w
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hY : ∀ Nz Nv : ℕ, ∑ k ∈ range (min 𝓜.degZ Nz + 1), ∑ β ∈ range (Nv + 1),
      (lam Nv β : ℂ) • (((β.factorial : ℂ))⁻¹ • iteratedDeriv β (F k) 0) =
      wvec μ (fun w => ∑ k ∈ range (min 𝓜.degZ Nz + 1), ∑ β ∈ range (Nv + 1),
        (lam Nv β : ℂ) * 𝓜.phiLet w α k β) := by
    intro Nz Nv
    calc _ = ∑ k ∈ range (min 𝓜.degZ Nz + 1), wvec μ (fun w => ∑ β ∈ range (Nv + 1),
          (lam Nv β : ℂ) * 𝓜.phiLet w α k β) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun β _ => by rw [hTay k β]]
          exact wvec_sum _ μ (fun β => (lam Nv β : ℂ)) (fun β w => 𝓜.phiLet w α k β)
      _ = _ := k2_wvec_sum1 _ μ _
  -- the bound of (B25) after Cauchy in `u`
  set Bk : ℝ := K.CB * (2 * (n : ℝ) + 2) ^ K.CB * Real.exp (K.CB * T) with hBk
  have hBk0 : 0 ≤ Bk := by positivity
  set Bα : ℝ := Bk / K.ρu ^ (α.1 + α.2.1 + α.2.2) with hBα
  have hBα0 : 0 ≤ Bα := div_nonneg hBk0 (pow_nonneg hρu.le _)
  have hBnd : ∀ z : ℂ, ‖z‖ ≤ Real.exp K.ν → ∀ v ∈ InterpLog.tube K.rv,
      ‖∑ k ∈ range (𝓜.degZ + 1), z ^ k • F k v‖ ≤ Bα := by
    intro z hz v hv
    set cc : ℕ × ℕ × ℕ → EuclideanSpace ℂ (Word d t) := fun α' => wvec μ (fun w =>
      ∑ k ∈ range (𝓜.degZ + 1), z ^ k * ∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.Φv w ρ α' k v) with hcc
    have hlhs : ∑ k ∈ range (𝓜.degZ + 1), z ^ k • F k v = cc α := by
      simp_rw [hFeq]
      exact wvec_sum _ μ _ _
    rw [hlhs]
    by_cases hαbox : α ∈ boxU 𝓜.degU
    · refine k2_cauchy3 𝓜.degU cc hρu (fun u hu => ?_) hαbox
      have e1 : ∑ α' ∈ boxU 𝓜.degU, (u 0 ^ α'.1 * u 1 ^ α'.2.1 * u 2 ^ α'.2.2) • cc α' =
          wvec μ (fun w => ∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.phiAt w ρ u z v) := by
        rw [wvec_sum]
        congr 1
        funext w
        simp only [RDModel.phiAt, Finset.mul_sum]
        rw [Finset.sum_comm (s := (univ : Finset (Fin t → Fin m)))]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ρ _ => ?_
        ring
      rw [e1]
      have h2 := (norm_wvec_sq hμ _).trans_le (hH.kbd u (fun i => (hu i).le) z hz v hv)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBk0 two_ne_zero).1 h2
    · have h0 : cc α = 0 := by
        rw [hcc]
        dsimp only
        rw [show (fun w => ∑ k ∈ range (𝓜.degZ + 1), z ^ k *
            ∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.Φv w ρ α k v) = fun _ => 0 from
          funext fun w => by simp [hH.deg w _ α _ (Or.inl hαbox)]]
        exact k2_wvec_zero μ
      rw [h0, norm_zero]
      exact hBα0
  -- the orders
  set L := scaleL n s with hL
  have hratio : Bα / Real.exp (-D * L) ≤ Real.exp (A * L) := by
    have h1 : Bk ≤ Real.exp ((3 * K.CB + K.CB * CT + 1) * L) :=
      poly_exp_le hCB hCT hs0 hs1 hT0 hT1
    have h2 : (K.ρu⁻¹) ^ (α.1 + α.2.1 + α.2.2) ≤ Real.exp (Cd * L * |Real.log K.ρu|) := by
      have := va_pow_le_exp_abs_log (inv_pos.2 hρu) hα
      rwa [Real.log_inv, abs_neg] at this
    have h3 : Real.exp (D * L) ≤ Real.exp (|D| * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith))
    have e : Bα / Real.exp (-D * L) = Bk * (K.ρu⁻¹) ^ (α.1 + α.2.1 + α.2.2) * Real.exp (D * L) := by
      rw [hBα, inv_pow, neg_mul, Real.exp_neg]
      field_simp
    rw [e]
    calc Bk * (K.ρu⁻¹) ^ (α.1 + α.2.1 + α.2.2) * Real.exp (D * L)
        ≤ Real.exp ((3 * K.CB + K.CB * CT + 1) * L) * Real.exp (Cd * L * |Real.log K.ρu|) *
            Real.exp (|D| * L) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) h3 (Real.exp_pos _).le
            (by positivity)
      _ = Real.exp (A * L) := by
          rw [← Real.exp_add, ← Real.exp_add, hA]
          ring_nf
  have hlog : Real.log (max 1 (Bα / Real.exp (-D * L))) ≤ A * L :=
    va_log_max_le (by positivity) hratio
  have hN : K₀ * (1 + Real.log (max 1 (Bα / Real.exp (-D * L)))) ≤
      (cutL (K₀ * (1 + A)) n s : ℝ) := by
    have hc : K₀ * (1 + A) * L ≤ (cutL (K₀ * (1 + A)) n s : ℝ) := Nat.le_ceil _
    refine le_trans ?_ hc
    have : 1 + A * L ≤ (1 + A) * L := by nlinarith
    calc K₀ * (1 + Real.log (max 1 (Bα / Real.exp (-D * L)))) ≤ K₀ * (1 + A * L) :=
          mul_le_mul_of_nonneg_left (by linarith) hK₀.le
      _ ≤ K₀ * ((1 + A) * L) := mul_le_mul_of_nonneg_left this hK₀.le
      _ = K₀ * (1 + A) * L := by ring
  -- the two cutoffs
  have hmain := hcut (E := EuclideanSpace ℂ (Word d t)) 𝓜.degZ F 𝓜.dom hUo hUt hFd Bα
    (Real.exp (-D * L)) (Real.exp_pos _) hBnd (cutL (K₀ * (1 + A)) n s) (cutL (K₀ * (1 + A)) n s)
    hN hN
  rw [hX, hY, k2_wvec_sub] at hmain
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmain 2
  rw [norm_wvec_sq hμ] at hsq
  -- orders `k > degZ` vanish
  have hphi0 : ∀ w k β, 𝓜.degZ < k → 𝓜.phiLet w α k β = 0 := by
    intro w k β hk
    simp only [RDModel.phiLet, taylorCoef]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [hH.deg w ρ α k (Or.inr hk)]
    simp [Pi.zero_def]
  have hS : ∀ (g : ℕ → ℝ), (∀ k, 𝓜.degZ < k → g k = 0) → ∀ Nz : ℕ,
      ∑ k ∈ range (Nz + 1), g k = ∑ k ∈ range (min 𝓜.degZ Nz + 1), g k := by
    intro g hg Nz
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => hg k ?_
    simp only [Finset.mem_range] at hk hk'
    rcases min_choice 𝓜.degZ Nz with h | h <;> rw [h] at hk' <;> omega
  -- real parts, word by word
  rw [levelNormSq_eq]
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsq
  simp only [levFn_self]
  by_cases hlive : P.live w
  · refine mul_le_mul_of_nonneg_left ?_ (hμ w)
    rw [hH.kid α w hlive]
    set N := cutL (K₀ * (1 + A)) n s with hNdef
    have hre : ((coefFn P Qd R Dp rb bexp n T α t w : ℂ) -
        ∑ k ∈ range (min 𝓜.degZ N + 1), ∑ β ∈ range (N + 1),
          (lam N β : ℂ) * 𝓜.phiLet w α k β).re =
        coefFn P Qd R Dp rb bexp n T α t w -
          ∑ k ∈ range (N + 1), ∑ β ∈ range (N + 1), lam N β * (𝓜.phiLet w α k β).re := by
      rw [hS (fun k => ∑ β ∈ range (N + 1), lam N β * (𝓜.phiLet w α k β).re)
        (fun k hk => Finset.sum_eq_zero fun β _ => by rw [hphi0 w k β hk]; simp) N]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul]
    rw [← hre]
    set z := ((coefFn P Qd R Dp rb bexp n T α t w : ℂ) -
        ∑ k ∈ range (min 𝓜.degZ N + 1), ∑ β ∈ range (N + 1),
          (lam N β : ℂ) * 𝓜.phiLet w α k β)
    calc z.re ^ 2 = |z.re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  · have h0 : liveMass (P.toTree hd) w = 0 := by
      unfold liveMass
      exact if_neg hlive
    rw [h0, zero_mul]
    exact mul_nonneg (hμ w) (sq_nonneg _)

/-- **K2-CUT**, under the name requested by the prover task (same type as `k2_cutoff`, which has
the frozen statement `AHRDNodes.lean:111` verbatim). -/
theorem k2_cutoff_proof {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (CT Cd D : ℝ) (hCT : 0 ≤ CT)
    (hCd : 0 ≤ Cd) :
    ∃ (Cz Cv : ℝ) (lam : ℕ → ℕ → ℝ), 0 ≤ Cz ∧ 0 ≤ Cv ∧ (∀ N j, 0 ≤ lam N j ∧ lam N j ≤ 1) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < s → s < 1 / 2 → 0 ≤ T → T ≤ CT * scaleL n s →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
        (P.toTree hd).levelNormSq (fun tt w => coefFn P Qd R Dp rb bexp n T α tt w -
          levFn t (fun w => ∑ k ∈ range (cutL Cz n s + 1), ∑ β ∈ range (cutL Cv n s + 1),
            lam (cutL Cv n s) β * (𝓜.phiLet w α k β).re) tt w) t ≤
          Real.exp (-D * scaleL n s) ^ 2 :=
  k2_cutoff hd K hK CT Cd D hCT hCd

end CritFPTAS.AH.N
