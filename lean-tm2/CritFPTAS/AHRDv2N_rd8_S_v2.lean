import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `rd8_S_v2` (RD8v2): the bare `p₀`-moment of `S` at each hidden datum

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rd8_S_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FIBRE `fibre_hyps` (the explicit hypothesis
`H_fibre_hyps`).  Root theorems used directly: `AH.r20_sum`, `AH.expect_prod_blocks` (`ahm2bFinal`).

Proof: the proof of the v1 node `N.rd8_S` (`ahm2bN_rd8_S.lean:1835–1997`) **copied**, with three changes:
(1) at the instance, the v1 model is the fibre `𝓜₂.fibre η₂` and its `RDHyps` is `H_fibre_hyps … η₂`
(mask threshold −1, same `K`, `ε`), the hidden datum is the point `()`; (2) the step
`refine le_trans ?_ (hH.r19 b₀ hb₀)` is replaced by a `change` of the goal to the (R19) integrand at `η₂`
(repair R-M2 proof change 1, "Stop at `AS(η)`"); the slot-fibre decomposition `bareE_le_of_fiber`/`fib_sum`
is at the true threshold `T` (it needs no `RDHyps`), and `fibre_bound` (T-free) is applied to the fibre;
(3) `H_r20_sum`, `H_expect_prod_blocks` are the proved root theorems.
-/

namespace CritFPTAS.AH.N2

open Finset CritFPTAS.AH.N.RD8S

theorem rd8_S_v2
    (H_fibre_hyps : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (_hK : K.Ok) (ε ξ Ccap : ℝ)
      (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ)
      (_hH : RDHyps2 _hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (η₀ : 𝓜.base.ΦHid),
      RDHyps _hd (𝓜.fibre η₀) K ε ξ Ccap Dp rb bexp n s (-1) R)
    {d : ℕ} (hd : 2 ≤ d) {ϑ p₀ : ℝ} {κ c : ℚ}
    (hϑ : max (thetaW d) (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1 / Real.sqrt d) (hp₀ : 2 < p₀)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hκϑ : ∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ b₀ ξ₀ : ℝ, 0 < b₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀S : ℝ, 0 < t₀S ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀S →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            𝓜.r19At n T (K.c19 b₀) b₀ η := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hθ := thetaW_pos hd
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (d : ℝ))
    ((le_max_right _ _).trans hϑ.le)
  have hsq : 1 < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hϑlt1 : ϑ < 1 := hϑ1.trans ((div_lt_one (by linarith)).2 hsq)
  obtain ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, HR⟩ := CritFPTAS.AH.r20_sum hd hθ hϑ hϑlt1
  obtain ⟨Cp, hCp, Hpow⟩ := expect_one_add_rpow_le.{0} p₀ hp₀.le
  refine ⟨ε₀, hε₀, fun K hK ε hε hεε₀ => ?_⟩
  have hK' := hK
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
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ B 𝓜₂ Ccap hH₂ η₂ y hy
  -- the fibre at the hidden datum `η₂` (FIBRE): a v1 instance with the same constants and loss
  let 𝓜 : RDModel P Qd t H Qlen r₁ κ c B := 𝓜₂.fibre η₂
  have hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s (-1) R :=
    H_fibre_hyps hd 𝓜₂ K hK' ε ξ Ccap Dp rb bexp n s T R hH₂ η₂
  let η : 𝓜.ΦHid := ()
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
  -- RD8 at the hidden datum: condition on the slot path; stop before (R19) (repair R-M2)
  change 𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
    bareE P Qd n T t (fun w _ => Real.exp (K.c19 b₀ * ∑ s' ∈ Finset.range (t + 1),
      ∑ m' ∈ Finset.Icc 1 (t + 1), Real.exp (-(b₀ * m')) * 𝓜.Wenv w s' m' ^ 2))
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
        exact fibre_bound (𝓜 := 𝓜) (@CritFPTAS.AH.expect_prod_blocks.{0, 0, 0}) hH hκ hc ⟨hξ, hξ1⟩ σ η h ht₀ ht₀1 hy hrz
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


end CritFPTAS.AH.N2
