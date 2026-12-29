import CritFPTAS.ScaleMain
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.ScaleDampNeg

/-!
# SCALE-U: assembly of scale.md §6 (11)–(12) and products.tex eq:balanceU

`scale_damping_of_nonneg` is `ScaleMain.scale_damping` with the extra hypothesis `0 ≤ p₀`
(the source has `p₀ > 2`; `hypm` applies `scale_damping` with the `p₀ > 2` of `scale_thm3`).
`scale_damping_proof` is the exact statement of `ScaleMain.scale_damping`. Its case `p₀ < 0` is
vacuous: the hypothesis `MomentMax … p₀ C` (for all directed problems) is unsatisfiable for
`p₀ < 0` (`CritTree.not_momentMax_of_neg`, ScaleDampNeg.lean: on the complete `d`-ary tree of height
`h`, `(DA)^{p₀} + (A^∨/D)^{p₀} ≥ 2 (∏_{k ≤ h} d(1 - z_k))^{p₀/2}` and the critical product tends to
`0`, ScaleDampCrit.lean).

Constants (all depending only on `d`, the window `r_b` and the exponent `b`, as in scale.md
line 270): `b₀ = ⌈2 log Cb⌉`; `M = max(C_cyc, 0) + 1 + (r_b+1) d^{r_b+1}` (remaining damping
charge, `C_cyc` from `bareCycle_unif_proof`); `θ = 1/(2M)` (so `E e^{θR_t} ≤ 2` by
`ordered_moments`); `a = θ/(1 + b log 2 + log Cb)`; `C' = max(C, 4)`.

* (12): for `b ≥ 2 log Cb`, `UA ≤ DA` and `UA^∨ ≤ A^∨/D` pointwise on live histories
  (`sdl_UA_le`), hence `E max[(UA)^{p₀} + (UA^∨)^{p₀}] ≤ E max[(DA)^{p₀} + (A^∨/D)^{p₀}] ≤ C`
  for `p₀ ≥ 0` (monotonicity of `x ↦ x^{p₀}`).
* `E max_t (e^{aR_t} + U_t^{-a}) ≤ E 2e^{θR_n} ≤ 4` (`sdl_conj2_pt`; `R` is nondecreasing).
* `E_{μ_t}(D/U)^a ≤ E e^{θR_t} ≤ 2` (`sdl_conj3_pt`).
-/

namespace CritFPTAS

open DeletionTree

/-- **SCALE-U for `p₀ ≥ 0`** (scale.md §6, (11)–(12); products.tex eq:balanceU): the statement of
`ScaleMain.scale_damping` with the additional hypothesis `0 ≤ p₀`. -/
theorem scale_damping_of_nonneg {d : ℕ} (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r)
    {Cb p₀ C : ℝ} (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb) (hp₀ : 0 ≤ p₀)
    (hthm : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      FarOne hd P Nf (P.tableFactor tab) ∧ MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C) :
    ∀ rb : ℕ, Nf ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ a C' : ℝ, 0 < a ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (Dp : V → ℝ),
        P.S.card ≤ n → P.DampSandwich Dp n →
          DampedMoments hd P (P.tableFactor tab) Dp rb bexp p₀ a C' := by
  obtain ⟨Ccyc, hcyc⟩ := bareCycle_unif_proof hd
  intro rb hrb
  refine ⟨⌈2 * Real.log Cb⌉₊, fun bexp hbexp => ?_⟩
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlC : 0 ≤ Real.log Cb := Real.log_nonneg hCb
  have hb0 : (0 : ℝ) ≤ bexp := Nat.cast_nonneg _
  have hmc : 0 ≤ max Ccyc 0 := le_max_right _ _
  set M : ℝ := max Ccyc 0 + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) with hMdef
  have hM0 : 0 < M := by positivity
  set θ : ℝ := 1 / (2 * M) with hθdef
  have hθ0 : 0 < θ := by positivity
  set κ : ℝ := 1 + bexp * Real.log 2 + Real.log Cb with hκdef
  have hκ0 : 0 < κ := by positivity
  have haθ : θ / κ * (1 + bexp * Real.log 2 + Real.log Cb) ≤ θ :=
    le_of_eq (div_mul_cancel₀ θ hκ0.ne')
  have ha0 : 0 < θ / κ := div_pos hθ0 hκ0
  have hb : 2 * Real.log Cb ≤ bexp := le_trans (Nat.le_ceil _) (by exact_mod_cast hbexp)
  refine ⟨θ / κ, max C 4, ha0, fun V _ _ P n Dp hn hs => ?_⟩
  obtain ⟨hfar, hmom⟩ := hthm V P
  have hcyc' : UnifRem P.bareLiveP P.bareCycleCharge (max Ccyc 0) :=
    fun k t w => le_trans (hcyc V P k t w) (le_max_left _ _)
  have hexp := P.sdl_expmom hd hcyc' hn hs rb (M := M) le_rfl hM0
  have hDp0 : ∀ v, 0 ≤ Dp v := fun v => (P.sdl_sandwich_bounds hs v).1
  refine ⟨fun n' => ?_, fun n' => ?_, fun t => ?_⟩
  · -- (12): `UA ≤ DA`, `UA^∨ ≤ A^∨/D` pointwise
    refine le_trans ?_ (le_trans (hmom n') (le_max_left _ _))
    refine sdl_nomE_mono n' fun w => ?_
    refine s1_lmf_mono P.liveP 0 (fun t _ w hw => ?_) n' w
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := P.sdl_UA_le hd tab hCb htab hfar hs hrb hb w hw
    exact add_le_add (Real.rpow_le_rpow h1 h2 hp₀) (Real.rpow_le_rpow h3 h4 hp₀)
  · -- exponential moments of `R` and of `U^{-1}`
    refine le_trans ?_ (le_max_right _ _)
    have hmono : ∀ t (w : Word d t) ℓ, 2 * Real.exp (θ * P.dampCharge Dp rb t w) ≤
        2 * Real.exp (θ * P.dampCharge Dp rb (t + 1) (ext w ℓ)) := by
      intro t w ℓ
      have h := sdl_cumSum_mono P.liveP _ (P.sdl_charge_nonneg Dp hDp0 rb) w ℓ
      have h' : θ * P.dampCharge Dp rb t w ≤ θ * P.dampCharge Dp rb (t + 1) (ext w ℓ) :=
        mul_le_mul_of_nonneg_left h hθ0.le
      linarith [Real.exp_le_exp.2 h']
    calc nomE (liveMax P.liveP (fun t w => Real.exp (θ / κ * P.dampCharge Dp rb t w) +
          P.dampU Dp rb bexp t w ^ (-(θ / κ)))) n'
        ≤ nomE (fun t w => 2 * Real.exp (θ * P.dampCharge Dp rb t w)) n' := by
          refine sdl_nomE_mono n' fun w => ?_
          refine le_trans (s1_lmf_mono P.liveP 0
            (G := fun t w => 2 * Real.exp (θ * P.dampCharge Dp rb t w))
            (fun t _ w hw => P.sdl_conj2_pt hs rb bexp hCb ha0 haθ w hw) n' w) ?_
          exact s1_lmf_le_self P.liveP 0 hmono (fun t w => by positivity) n' w
      _ = 2 * nomE (fun t w => Real.exp (θ * P.dampCharge Dp rb t w)) n' := sdl_nomE_smul _ _ _
      _ ≤ 2 * 2 := by linarith [hexp n']
      _ = 4 := by norm_num
  · -- level moments of `D/U`
    refine le_trans ?_ ((hexp t).trans ((by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _)))
    unfold nomE
    refine Finset.sum_le_sum fun w _ => ?_
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left
        (P.sdl_conj3_pt hd tab hCb htab hfar hs hrb bexp ha0 haθ w hw) hm
    · exact mul_nonneg hm (Real.exp_pos _).le

/-- **SCALE-U, exact statement of `ScaleMain.scale_damping`.** For `p₀ ≥ 0` this is
`scale_damping_of_nonneg`. For `p₀ < 0` the hypothesis `hthm` is contradictory: on the complete
`d`-ary tree of large height the level moment of `MomentMax` exceeds `C`
(`CritTree.not_momentMax_of_neg`). (Remark, not formalized: (12) itself fails for `p₀ < 0` on a
finite copy of that family, so this case holds only vacuously; the source and the consumer `hypm`
have `p₀ > 2`.) -/
theorem scale_damping_proof {d : ℕ} (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb p₀ C : ℝ}
    (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb)
    (hthm : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      FarOne hd P Nf (P.tableFactor tab) ∧ MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C) :
    ∀ rb : ℕ, Nf ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp → ∃ a C' : ℝ, 0 < a ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (Dp : V → ℝ),
        P.S.card ≤ n → P.DampSandwich Dp n →
          DampedMoments hd P (P.tableFactor tab) Dp rb bexp p₀ a C' := by
  by_cases hp₀ : 0 ≤ p₀
  · exact scale_damping_of_nonneg hd tab hCb htab hp₀ hthm
  · exfalso
    obtain ⟨h, hh⟩ := CritTree.not_momentMax_of_neg hd tab C hCb htab (lt_of_not_ge hp₀)
    exact hh (hthm (List (Fin d)) (CritTree.tP d h)).2

/-- Splice check: `hypm` assembles from `scale_thm3` and `scale_damping_of_nonneg` (the `p₀ > 2`
of `scale_thm3` gives `0 ≤ p₀`). -/
example {d : ℕ} (hd : 2 ≤ d) : HYPM d hd := by
  obtain ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm⟩ := scale_thm3 hd
  exact ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm,
    scale_damping_of_nonneg hd tab hCb htab (by linarith) hthm⟩

/-- Splice check: `hypm` assembles verbatim with `scale_damping_proof` in place of
`scale_damping`. -/
example {d : ℕ} (hd : 2 ≤ d) : HYPM d hd := by
  obtain ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm⟩ := scale_thm3 hd
  exact ⟨r, Nf, tab, Cb, p₀, C, hNr, hCb, hp₀, htab, hthm,
    scale_damping_proof hd tab hCb htab hthm⟩

end CritFPTAS
