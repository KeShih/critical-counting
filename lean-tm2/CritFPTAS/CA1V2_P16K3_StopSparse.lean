import CritFPTAS.CA1V2_P16K3_StopQueries

/-! Stronger change estimate for U4. This refines the proof of
`P16.altAgy.u6_diff_bound` in three ways. The decay uses the early price
before comparison with `thetaR2`. The depth hypothesis is the geometric
one needed by `truncCut_eq_or_deep`. The right hand side contains only
linearly many preassigned words in the gap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P16 ConcreteD
open SC.Proj SCShort SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree
open altAgy altAgyR2
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Jstop : {d : ℕ} → (x : Instc d) → Word d x.t → D6.Index d x.t →
    Cut x.V d → ℕ → ℕ → Finset (Wd d)
  | 0, _, _, _, _, _, _ => ∅
  | _+1, x, w, i, T, L, g => queryWords x w i T L g

lemma Jstop_card {d : ℕ} (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t)
    (T : Cut x.V d) (L g : ℕ) :
    (Jstop x w i T L g).card ≤ (1+g) * (tips (d-1) L).card := by
  cases d with
  | zero => simp [Jstop]
  | succ n => exact queryWords_card x w i T L g

lemma Jstop_sub {d : ℕ} (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t)
    (T : Cut x.V d) (L g : ℕ) :
    Jstop x w i T L g ⊆ T.S.filter (fun y => y.length ≤ g) := by
  cases d with
  | zero => simp [Jstop]
  | succ n => exact inter_subset_left

section Rate
variable {n : ℕ}

lemma dpow_la_le_early_pow (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) (g : ℕ) :
    let s₀ := D0.small hd ε
    let Lblk := D0.len (n + 1) s₀
    let Bbuf := D0.buffer (n + 1) s₀
    let ω := ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)
    dpow n ((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      C_la hd ε * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g := by
  dsimp only
  let s₀ := D0.small hd ε
  let Lblk := D0.len (n + 1) s₀
  let Bbuf := D0.buffer (n + 1) s₀
  let ω := ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := ConcreteCA1.L.log_pos_of_two_le hd
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hL0 : (0 : ℝ) < Lblk := by exact_mod_cast hL1
  -- Lower bound `la Lblk (lamK ω g Bbuf) ≥ (1 - ω) * g - (4 * Bbuf + Lblk + 5)`
  have hla_ge : (1 - ω) * (g : ℝ) - ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) ≤
      (la Lblk (lamK ω g Bbuf) : ℝ) := by
    by_cases hlam : 1 ≤ lamK ω g Bbuf
    · have hspec := (Probe2Layout.la_spec hL1 hlam).2
      have hrew : (Lblk * (⌊(lamK ω g Bbuf - 1) / (Lblk : ℝ)⌋₊ + 1) : ℝ) =
          (la Lblk (lamK ω g Bbuf) : ℝ) + (Lblk : ℝ) := by
        unfold la; push_cast; ring
      rw [hrew] at hspec
      unfold lamK at hspec ⊢
      push_cast; linarith only [hspec]
    · unfold lamK at hlam
      have hnn : (0 : ℝ) ≤ (la Lblk (lamK ω g Bbuf) : ℝ) := Nat.cast_nonneg _
      push_cast; linarith only [hlam, hnn, hL0]
  -- Rate check: `(1 - epsZ8/2) * (1 - ω) * log d ≥ log d - D0.early`
  have hrate : (Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) ≤
      (1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ) := by
    have heps : epsZ8 hd ε ≤ decRate hd ε / 2 := epsZ8_le_decRate_half hd ε
    have hdec : decRate hd ε * Real.log ((n + 1 : ℕ) : ℝ) = D0.beta hd ε / 4 := by
      unfold decRate; field_simp [hlog.ne']
    have hbe : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have hbp : 0 ≤ D0.beta hd ε := (D0.beta_pos hd h).le
    have h1 : epsZ8 hd ε / 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤ D0.early hd ε / 16 := by
      have : epsZ8 hd ε * Real.log ((n + 1 : ℕ) : ℝ) ≤ (decRate hd ε / 2) * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right heps hlog.le
      linarith only [this, hdec, hbe]
    have hω_le : ω ≤ D0.early hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hω_log : ω * Real.log ((n + 1 : ℕ) : ℝ) ≤ D0.early hd ε / 4 := by
      have := mul_le_mul_of_nonneg_right hω_le hlog.le
      have heq : D0.early hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) * Real.log ((n + 1 : ℕ) : ℝ) =
          D0.early hd ε / 4 := by field_simp [hlog.ne']
      linarith only [this, heq]
    have hω0 : 0 ≤ ω := le_min (by norm_num) (div_nonneg (D0.early_pos hd h).le (by positivity))
    have heps0 : 0 ≤ epsZ8 hd ε := (epsZ8_pos hd ε h).le
    have hprod_nn : 0 ≤ (epsZ8 hd ε / 2) * ω * Real.log ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [h1, hω_log, hprod_nn, D0.early_pos hd h]
  have heps_le1 : epsZ8 hd ε / 2 ≤ 1 := by
    have h1 := epsZ8_le_decRate_half hd ε
    have h2 := beta_le_tiny_log hd ε h
    have hdec : decRate hd ε = D0.beta hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) := rfl
    have : decRate hd ε ≤ 1 := by rw [hdec, div_le_one (by positivity)]; linarith only [h2, hlog]
    linarith only [h1, this]
  have hmain : dpow n ((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      C_la hd ε * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g := by
    unfold dpow C_la
    rw [Real.rpow_def_of_pos hd0, mul_pow, inv_pow, ← Real.exp_nat_mul,
      ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ), ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ),
      Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hla_ge (show 0 ≤ 1 - epsZ8 hd ε / 2 by linarith only [heps_le1])
    have hstep1 : Real.log ((n + 1 : ℕ) : ℝ) * -((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) -
          ((1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ)) * (g : ℝ) := by
      nlinarith only [hmul, hlog]
    have hstep2 : Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) := by
      have heps0 : 0 ≤ epsZ8 hd ε := (epsZ8_pos hd ε h).le
      have hc0 : (0 : ℝ) ≤ ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) * ((epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) := by positivity
      have hrw : Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) =
          Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) -
            Real.log ((n + 1 : ℕ) : ℝ) * ((epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) := by ring
      linarith only [h0, hrw]
    have hstep3 : -((1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ)) * (g : ℝ) ≤
        -(Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) * (g : ℝ) := by
      nlinarith only [hrate, Nat.cast_nonneg (α := ℝ) g]
    have hgoal_rw : Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        (-(Real.log ((n + 1 : ℕ) : ℝ) * (g : ℝ)) + (g : ℝ) * D0.early hd ε) =
        Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        -(Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) * (g : ℝ) := by ring
    change Real.log ((n + 1 : ℕ) : ℝ) * -((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        (-(Real.log ((n + 1 : ℕ) : ℝ) * (g : ℝ)) + (g : ℝ) * D0.early hd ε)
    rw [hgoal_rw]
    linarith only [hstep1, hstep2, hstep3]
  exact hmain

end Rate

private lemma la_le_g {L Bbuf g : ℕ} (hL : 1 ≤ L) {ω : ℝ} (hω : 0 ≤ ω) :
    la L (lamK ω g Bbuf) ≤ g := by
  by_cases hlam : 1 ≤ lamK ω g Bbuf
  · have hspec := (Probe2Layout.la_spec hL hlam).1
    unfold lamK at hspec
    have h1 : (1 - ω) * (g : ℝ) ≤ (g : ℝ) := by nlinarith only [hω, Nat.cast_nonneg (α := ℝ) g]
    have h2 : (la L (lamK ω g Bbuf) : ℝ) ≤ (g : ℝ) := by
      unfold lamK; linarith only [hspec, h1, Nat.cast_nonneg (α := ℝ) Bbuf]
    exact_mod_cast h2
  · have hzero : ⌊(lamK ω g Bbuf - 1) / (L : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
        exact (div_lt_one hL0).mpr (by linarith only [hlam, hL0]))
    unfold la; rw [hzero, mul_zero]; exact Nat.zero_le g

private lemma u6_sparse_succ {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (ht : 1 ≤ x.t)
    (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ) (hr : 4 * (g + (plan hd Q ε h).block.Lblk +
      (plan hd Q ε h).block.bblk + 4) + 1 ≤ r) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤
      C_u6 hd ε h * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g *
        ∑ wy ∈ queryWords x w i T (D0.len (n+1) (D0.small hd ε)) g,
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  let K₀ := D6.Grid L₀ p x
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let pmFn := D6.promote x w draw.status (some a)
  let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
  let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
  let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  let Δ := ∑ wy ∈ queryWords x w i T (D0.len (n+1) (D0.small hd ε)) g,
    |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
      (ConcreteD.bv draw.redraw)|
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun _ _ => abs_nonneg _
  let Lblk := K₀.Lblk
  let bblk := K₀.bblk
  let Bbuf := K₀.Bbuf
  let ω := K₀.omegaK4
  let D := g + Lblk + bblk + 4
  have h4D : 4 * D + 1 ≤ r := hr
  obtain ⟨u, _, _, _, hcut, _, hbal, _⟩ := physical_cut_adm hd x ht w hw i a hphys hwgt
  rcases truncCut_eq_or_deep hcut hbal h4D with heq | ⟨hmn_r_lay, hmn_r1_lay⟩
  · -- Case 1: `truncCut T r = truncCut T (r + 1)` ⇒ `D_r = D_r1` ⇒ diff = 0!
    have hDeq : D_r = D_r1 := slot_eq_of_truncCut_eq x w i a hphys heq
    have hsteq : st_r = st_r1 := by simp only [st_r, st_r1, hDeq]
    change ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤ _
    rw [hDeq, hsteq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (C_u6_nonneg hd ε h) (pow_nonneg (by positivity) _)) hΔ0
  · -- Case 2: Both `T0D D_r` and `T0D D_r1` have `mn ≥ D + 1`!
    have hDc_r : D_r.c = truncCut T r := slot_c_eq x w i a hphys r
    have hDc_r1 : D_r1.c = truncCut T (r + 1) := slot_c_eq x w i a hphys (r + 1)
    have hmn_r : D + 1 ≤ (D8.T0D D_r).mn := by unfold D8.T0D; rw [hDc_r]; exact hmn_r_lay
    have hmn_r1 : D + 1 ≤ (D8.T0D D_r1).mn := by unfold D8.T0D; rw [hDc_r1]; exact hmn_r1_lay
    have hpmn_r : D ≤ (promAt (D8.T0D D_r) st_r).mn := by
      have := promAt_mn_ge (D8.T0D D_r) st_r; omega
    have hpmn_r1 : D ≤ (promAt (D8.T0D D_r1) st_r1).mn := by
      have := promAt_mn_ge (D8.T0D D_r1) st_r1; omega
    have hr1 : 1 ≤ r := by omega
    have hDr : D + 1 ≤ r := by omega
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    have hω0 : 0 ≤ ω := le_min (by norm_num) (div_nonneg (D0.early_pos hd h).le (by
      have := ConcreteCA1.L.log_pos_of_two_le hd; positivity))
    have hla_le : la Lblk (lamK ω g Bbuf) ≤ g := la_le_g hL1 hω0
    have hDu_eq : D_r.u = D_r1.u :=
      (slot_u_eq x w i a hphys r).trans (slot_u_eq x w i a hphys (r + 1)).symm
    let σu : Bool := decide (D_r.u ∈ draw.spin)
    have hσu_eq : decide (D_r1.u ∈ draw.spin) = σu := by rw [← hDu_eq]
    have hσ_agree : ∀ q : Pos n, q.length ≤ D →
        D8.sigTD D_r draw.spin q = D8.sigTD D_r1 draw.spin q := fun q hq =>
      slot_sigTD_agree x w i a hphys draw.spin (by omega)
    let T₁ : PTree n := promAt (D8.T0D D_r) st_r
    let T₂ : PTree n := promAt (D8.T0D D_r1) st_r1
    let σ₁ : Pos n → Bool := D8.sigTD D_r draw.spin
    let σ₂ : Pos n → Bool := D8.sigTD D_r1 draw.spin
    have hT1_mn : D ≤ T₁.mn := hpmn_r
    have hT2_mn : D ≤ T₂.mn := hpmn_r1
    have hLblk_eq : D0.len (n + 1) (D0.small hd ε) = Lblk := rfl
    have hbblk_eq : ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) = bblk := rfl
    -- `k4case2` is `.a` (if `la = 0`) or `.c` (if `la > 0`), IDENTICAL at `r` and `r + 1`!
    have hcase_eq : ∀ (D0 : D8.SlotD x.V (n + 1)), D + 1 ≤ (D8.T0D D0).mn →
        SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g (D8.T0D D0) D0.J (fun _ => False) =
          if la Lblk (lamK ω g Bbuf) = 0 then .a else .c := by
      intro D0 hmn0
      unfold SC.Phi.K4.k4case2
      dsimp only
      by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
      · rw [if_pos hl0, if_pos hl0]
      · rw [if_neg hl0, if_neg hl0]
        have hnot_b : ¬ ((∃ k ≤ la Lblk (lamK ω g Bbuf) / Lblk, SC.Phi.K4.notRegAt Lblk bblk (D8.T0D D0) D0.J k) ∨
            (∃ j ≤ la Lblk (lamK ω g Bbuf), SC.Phi.K4.exitsAt (D8.T0D D0) D0.J j)) := by
          rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
          · have hkl : k * Lblk ≤ la Lblk (lamK ω g Bbuf) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk
            obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J (k * Lblk))
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.notRegAt at hnr
            rw [hs] at hnr
            simp only [SC.Phi.K4.chainPath, List.length_map, List.length_range] at hsmn
            omega
          · obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J j)
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.exitsAt at hex
            rw [hs] at hex
            rcases hex with hleaf | hnone
            · obtain rfl := Option.some.inj hleaf
              simp [PTree.mn_leaf, SC.Phi.K4.chainPath] at hsmn; omega
            · cases hnone
        rw [if_neg hnot_b, if_neg (by simp)]
    unfold D8.link SCShort.z4UOrig SC.Proj.k4U
    dsimp only
    rw [hσu_eq, hcase_eq D_r hmn_r, hcase_eq D_r1 hmn_r1,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
    · -- Case `.a` (`la = 0`): difference is `(tv_r [] - tv_{r+1} []) * (1 - bv σu)`
      rw [if_pos hl0]
      simp only [yT, parS, ↓reduceIte]
      have hsp_eq : sp σ₁ [] = sp σ₂ [] := by unfold sp; dsimp only [σ₁, σ₂]; rw [hσ_agree [] (by simp)]
      rw [hsp_eq, show (tv T₁ σ₁ [] * (1 - bv σu) - sp σ₂ []) - (tv T₂ σ₂ [] * (1 - bv σu) - sp σ₂ []) =
          (tv T₁ σ₁ [] - tv T₂ σ₂ []) * (1 - bv σu) by ring, abs_mul]
      have htv0 : |tv T₁ σ₁ [] - tv T₂ σ₂ []| ≤ Δ := by
        have hsum := sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
          (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk {[]} (fun y hy => by simp at hy; subst hy; exact ⟨Nat.zero_le _,query_root _ _ _⟩)
        simp only [← hLblk_eq, Finset.sum_singleton] at hsum
        exact hsum
      have h1_le : (1 : ℝ) ≤ C_la hd ε * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g := by
        have hdp := dpow_la_le_early_pow hd ε h g
        dsimp only at hdp
        have h0 : la (D0.len (n + 1) (D0.small hd ε))
            (lamK (ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)) g (D0.buffer (n + 1) (D0.small hd ε))) = 0 := hl0
        rw [h0, Nat.cast_zero, mul_zero] at hdp
        simpa only [dpow, neg_zero, Real.rpow_zero] using hdp
      have hC_ge : C_la hd ε ≤ C_u6 hd ε h := by
        unfold C_u6; dsimp only
        have hpos : 0 ≤ 2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) +
            3 * (64 * ((n + 1 : ℕ) : ℝ) * (D0.len (n + 1) (D0.small hd ε) : ℝ)) := by positivity
        nlinarith only [hpos, C_la_pos hd ε]
      have hth_ge : (1 : ℝ) ≤ C_u6 hd ε h * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g :=
        h1_le.trans (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by positivity) _))
      calc |tv T₁ σ₁ [] - tv T₂ σ₂ []| * |1 - bv σu|
          ≤ Δ * 1 := mul_le_mul htv0 (abs_one_sub_bv σu) (abs_nonneg _) hΔ0
        _ = 1 * Δ := by ring
        _ ≤ (C_u6 hd ε h * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g) * Δ := mul_le_mul_of_nonneg_right hth_ge hΔ0
    · -- Case `.c` (`la = m0 * Lblk > 0`)
      rw [if_neg hl0]
      dsimp only
      let l := la Lblk (lamK ω g Bbuf)
      let a_pos : Pos n := SC.Phi.K4.chainPath D_r.J l
      have ha_agree : k4a Lblk Bbuf ω g D_r1.J = a_pos :=
        (slot_chainPath_agree x w i a hphys (by omega : l ≤ r)).symm
      have ha_r_eq : k4a Lblk Bbuf ω g D_r.J = a_pos := rfl
      rw [ha_r_eq, ha_agree]
      have hyT_eq : yT (pN n) σu σ₂ a_pos = yT (pN n) σu σ₁ a_pos := by
        unfold yT sp parS
        have h1 : σ₂ a_pos = σ₁ a_pos := (hσ_agree a_pos (by simp [a_pos, SC.Phi.K4.chainPath]; omega)).symm
        rw [h1]
        split_ifs with ha0
        · rfl
        · dsimp only [σ₁, σ₂]
          rw [hσ_agree a_pos.dropLast (by rw [List.length_dropLast]; simp [a_pos, SC.Phi.K4.chainPath]; omega)]
      change |((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos *
              yT (pN n) σu σ₁ a_pos) -
          ((tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos *
              yT (pN n) σu σ₂ a_pos)| ≤ _
      rw [hyT_eq]
      -- Split into `divdiff_diff` term + `k3Q_diff` term
      have hsplit : ((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos *
              yT (pN n) σu σ₁ a_pos) -
          ((tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos *
              yT (pN n) σu σ₁ a_pos) =
          ((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) - (tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) [])) * (1 - bv σu) +
          (k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos -
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos) *
              yT (pN n) σu σ₁ a_pos := by ring
      rw [hsplit]
      -- Bound Term 1 (`divdiff_diff_le` + `sum_tv_diff_sparse`)
      have hdd := divdiff_diff_le hd ε h T₁ T₂ σ₁ σ₂ D_r.J l
        (by rw [hbblk_eq]; omega) (by rw [hbblk_eq]; omega)
      dsimp only at hdd
      have hdd_sum : |tv T₁ σ₁ a_pos - tv T₂ σ₂ a_pos| +
          ∑ k ∈ range l,
            (|tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| +
              ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])|) ≤
          2 * Δ := by
        let U1 : Finset (Pos n) := (range l).image fun k => SC.Phi.K4.chainPath D_r.J (k + 1)
        let U2 : Finset (Pos n) := (range l).biUnion fun k =>
          (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]
        have hU1 : ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
            tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| ≤ Δ := by
          have hinj : Set.InjOn (fun k => SC.Phi.K4.chainPath D_r.J (k + 1)) (range l : Set ℕ) := by
            intro k₁ _ k₂ _ he
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; omega
          rw [← Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ h₁ _ h₂ he => hinj h₁ h₂ he]
          exact sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk U1 fun y hy => by
              obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
              have hkl := mem_range.mp hk
              refine ⟨?_, query_chain _ _ _ (show k+1 ≤ g by omega)⟩
              simp [SC.Phi.K4.chainPath]; omega
        have hU2 : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
            |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| ≤ Δ := by
          have hdisj : Set.PairwiseDisjoint (range l : Set ℕ) (fun k =>
              (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have hsum_eq : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| =
              ∑ y ∈ U2, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun j₁ _ j₂ _ he =>
              (List.cons.inj (List.append_cancel_left he)).1
          rw [hsum_eq]
          exact sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk U2 fun y hy => by
              obtain ⟨k, hk, hy'⟩ := mem_biUnion.mp hy
              obtain ⟨j, _, rfl⟩ := mem_image.mp hy'
              have hkl := mem_range.mp hk
              refine ⟨?_,query_side _ _ _ (show k ≤ g by omega) j⟩
              simp [SC.Phi.K4.chainPath]; omega
        have ha_le : |tv T₁ σ₁ a_pos - tv T₂ σ₂ a_pos| ≤
            ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
              tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| := by
          have hl1 : 0 < l := Nat.pos_of_ne_zero hl0
          have hmem : l - 1 ∈ range l := mem_range.mpr (by omega)
          have heq : SC.Phi.K4.chainPath D_r.J (l - 1 + 1) = a_pos := by rw [Nat.sub_add_cancel hl1]
          rw [← heq]
          exact single_le_sum (f := fun k => |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
            tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))|) (fun _ _ => abs_nonneg _) hmem
        -- Wait: `|tv a| + ∑_{k<l} (|tv (k+1)| + ∑_{j≠J k} |tv|) ≤ 2 * U1 + U2`! Even tighter:
        -- `a` is ALREADY the `k = l - 1` term, or `U1 ∪ U2` is disjoint! Since `U1` and `U2` are DISJOINT
        -- (`U1` has `a_pos.take (k+1)` while `U2` differs from `a_pos` at index `k`), `U1 + U2 ≤ Δ`!
        have hU12_disj : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hy1
          obtain ⟨k2, hk2, hy2'⟩ := mem_biUnion.mp hy2
          obtain ⟨j, hj, he⟩ := mem_image.mp hy2'
          have hlen := congrArg List.length he
          simp [SC.Phi.K4.chainPath] at hlen
          subst hlen
          rw [chainPath_succ_eq] at he
          exact (ne_of_mem_erase hj) (List.cons.inj (List.append_cancel_left he)).1
        have hU12 : ∑ k ∈ range l,
            (|tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| +
              ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])|) ≤ Δ := by
          rw [Finset.sum_add_distrib]
          have hinj1 : Set.InjOn (fun k => SC.Phi.K4.chainPath D_r.J (k + 1)) (range l : Set ℕ) := by
            intro k₁ _ k₂ _ he
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; omega
          have hdisj2 : Set.PairwiseDisjoint (range l : Set ℕ) (fun k =>
              (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have h1e : ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
              tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| = ∑ y ∈ U1, |tv T₁ σ₁ y - tv T₂ σ₂ y| :=
            (Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ h₁ _ h₂ he => hinj1 h₁ h₂ he).symm
          have h2e : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| =
              ∑ y ∈ U2, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj2).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun j₁ _ j₂ _ he =>
              (List.cons.inj (List.append_cancel_left he)).1
          rw [h1e, h2e, ← Finset.sum_union hU12_disj]
          exact sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk (U1 ∪ U2) fun y hy => by
              rcases mem_union.mp hy with h1 | h2
              · obtain ⟨k, hk, rfl⟩ := mem_image.mp h1
                have hkl := mem_range.mp hk
                refine ⟨?_, query_chain _ _ _ (show k+1 ≤ g by omega)⟩
                simp [SC.Phi.K4.chainPath]; omega
              · obtain ⟨k, hk, h2'⟩ := mem_biUnion.mp h2
                obtain ⟨j, _, rfl⟩ := mem_image.mp h2'
                have hkl := mem_range.mp hk
                refine ⟨?_,query_side _ _ _ (show k ≤ g by omega) j⟩
                simp [SC.Phi.K4.chainPath]; omega
        linarith only [ha_le, hU1, hU12]
      -- Bound Term 2 (`k3Q_diff_le` + `sum_tv_diff_sparse` + `sum_tvO_diff_chain_le`)
      let m0 := ⌊(lamK ω g Bbuf - 1) / (Lblk : ℝ)⌋₊
      have hl_eq : l = m0 * Lblk := by simp [l, la, m0, mul_comm]
      have hal : a_pos.length = m0 * Lblk := by
        simp [a_pos, SC.Phi.K4.chainPath, hl_eq]
      have hreg₁ : ∀ k < m0, isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false) (a_pos.take (k * Lblk)) = true := fun k hk => by
        have hlen : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        refine isRegOf_false_of_le_mn hL1 (D8.T0D D_r) _ (by rw [hlen]; exact dvd_mul_left Lblk k) ?_
        rw [hlen]; have : k * Lblk ≤ l := by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk.le
        omega
      have hreg₂ : ∀ k < m0, isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false) (a_pos.take (k * Lblk)) = true := fun k hk => by
        have hlen : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        refine isRegOf_false_of_le_mn hL1 (D8.T0D D_r1) _ (by rw [hlen]; exact dvd_mul_left Lblk k) ?_
        rw [hlen]; have : k * Lblk ≤ l := by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk.le
        omega
      have hnb_Q : ∀ k < m0, ∀ s' : Pos n, s'.length = Lblk →
          NotBelowOv (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') := by
        intro k hk s' hs' a' _ he ⟨hpre, hne⟩
        obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
        have hle := hpre.length_le
        have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        have hlen : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
          simp [hkl, hs']; ring
        rw [hlen, hal] at hle
        have hkm : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
        have heq_len : a_pos.length = (a_pos.take (k * Lblk) ++ s').length := by rw [hlen, hal]; omega
        exact hne (List.IsPrefix.eq_of_length hpre heq_len)
      have hkQ := k3Q_diff_le hd ε h T₁ T₂
        (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false))
        (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false))
        (some (a_pos, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
        σu σ₁ σ₂ a_pos m0 hal hreg₁ hreg₂
        (by rw [hbblk_eq]; simp [a_pos, SC.Phi.K4.chainPath]; omega)
        (by rw [hbblk_eq]; simp [a_pos, SC.Phi.K4.chainPath]; omega) hnb_Q
        (fun p hp => hσ_agree p (by simp [a_pos, SC.Phi.K4.chainPath] at hp; omega))
      dsimp only at hkQ
      -- Bound the shell-site sum in `hkQ` by `3 * Δ` (`Δ` for non-chain shells + `2 * Δ` for chain shells!)
      have hkQ_sum : ∑ k ∈ range m0, ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') -
            tf T₂ σ₂ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s')| ≤ 3 * Δ := by
        let sChain : ℕ → Pos n := fun k => (a_pos.take ((k + 1) * Lblk)).drop (k * Lblk)
        have hsChain_mem : ∀ k < m0, sChain k ∈ leaves (PTree.full Lblk : PTree n) := fun k hk => by
          rw [SC.Proj.mem_leaves_full]
          have h1 : (k + 1) * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hk
          rw [List.length_drop, List.length_take, min_eq_left h1, add_mul, one_mul, Nat.add_sub_cancel_left]
        have hchain_app : ∀ k < m0, a_pos.take (k * Lblk) ++ sChain k = SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk) := by
          intro k hk
          have h1 : k * Lblk ≤ (k + 1) * Lblk := Nat.mul_le_mul_right Lblk (Nat.le_succ k)
          have h2 : a_pos.take (k * Lblk) = (a_pos.take ((k + 1) * Lblk)).take (k * Lblk) := by
            rw [List.take_take, min_eq_left h1]
          rw [h2, List.take_append_drop]
          exact chainPath_take_eq (by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk)
        have hnot_pre : ∀ k < m0, ∀ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
            ¬ (a_pos.take (k * Lblk) ++ s') <+: a_pos := by
          intro k hk s' hs' hpre
          have hlen_s' := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
          have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
            rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
          have hlen_app : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
            rw [List.length_append, hkl, hlen_s']; ring
          have htk := List.prefix_iff_eq_take.mp hpre
          rw [hlen_app] at htk
          have h2 : a_pos.take ((k + 1) * Lblk) = a_pos.take (k * Lblk) ++ sChain k := by
            have := hchain_app k hk
            rw [chainPath_take_eq (by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk)]
            exact this.symm
          rw [h2] at htk
          exact (ne_of_mem_erase hs') (List.append_cancel_left htk)
        -- Split each `k` into `sChain k` (chain `tvO`) + `erase (sChain k)` (non-chain `tv`)
        have hsplit_k : ∀ k ∈ range m0,
            ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
              |tf T₁ σ₁ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') -
                tf T₂ σ₂ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s')| =
            |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
              tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| +
            ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
              |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| := by
          intro k hk
          have hkm := mem_range.mp hk
          rw [← Finset.add_sum_erase _ _ (hsChain_mem k hkm)]
          congr 1
          · rw [hchain_app k hkm]; rfl
          · refine sum_congr rfl fun s' hs' => ?_
            have hnp := hnot_pre k hkm s' hs'
            have hnp2 : ¬ a_pos <+: (a_pos.take (k * Lblk) ++ s') := fun ha => by
              have hls := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
              have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
                rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm.le)]
              have hlen_app : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
                rw [List.length_append, hkl, hls]; ring
              have hlen_le : (k + 1) * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hkm
              have h1 := List.prefix_iff_eq_take.mp ha
              rw [List.take_of_length_le (by have := ha.length_le; omega)] at h1
              exact hnp (h1 ▸ List.prefix_refl _)
            change |tvO T₁ σ₁ a_pos (pN n) _ - tvO T₂ σ₂ a_pos (pN n) _| = _
            rw [tvO_eq_tv_of_not_prefix T₁ σ₁ a_pos (pN n) _ hnp hnp2,
              tvO_eq_tv_of_not_prefix T₂ σ₂ a_pos (pN n) _ hnp hnp2]
        rw [sum_congr rfl hsplit_k, Finset.sum_add_distrib]
        -- Chain part `≤ 2 * Δ` via `sum_tvO_diff_chain_le`
        have hpart1 : ∑ k ∈ range m0,
            |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
              tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| ≤ 2 * Δ := by
          have hinj : Set.InjOn (fun k => (k + 1) * Lblk) (range m0 : Set ℕ) := fun k₁ _ k₂ _ he => by
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < Lblk) he; omega
          have hsub : (range m0).image (fun k => (k + 1) * Lblk) ⊆ range (l + 1) := fun t ht => by
            obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
            have h1 : (k + 1) * Lblk ≤ l := by
              rw [show l = m0 * Lblk by simp [l, la, m0, mul_comm]]
              exact Nat.mul_le_mul_right Lblk (mem_range.mp hk)
            exact mem_range.mpr (by omega)
          have hle1 : ∑ k ∈ range m0,
              |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
                tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| ≤
              ∑ t ∈ range (l + 1),
                |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t) -
                  tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t)| := by
            rw [← Finset.sum_image (f := fun t => |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t) -
                tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t)|) fun _ h₁ _ h₂ he => hinj h₁ h₂ he]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
          have hle2 := sum_tvO_diff_chain_le hd ε h T₁ T₂ σ₁ σ₂ D_r.J l
            (by rw [hbblk_eq]; omega) (by rw [hbblk_eq]; omega)
          dsimp only at hle2
          -- Side nodes `chainPath J j ++ [i]` (`j < l, i ≠ J j`) are pairwise distinct and `≤ l ≤ g`
          let Us : Finset (Pos n) := (range l).biUnion fun j =>
            (univ.erase (D_r.J j)).image fun i' => SC.Phi.K4.chainPath D_r.J j ++ [i']
          have hdisj : Set.PairwiseDisjoint (range l : Set ℕ) (fun j =>
              (univ.erase (D_r.J j)).image fun i' => SC.Phi.K4.chainPath D_r.J j ++ [i']) := by
            intro j₁ _ j₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have hUs : ∑ j ∈ range l, ∑ i' ∈ univ.erase (D_r.J j),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J j ++ [i']) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J j ++ [i'])| ≤ Δ := by
            have heq : ∑ j ∈ range l, ∑ i' ∈ univ.erase (D_r.J j),
                  |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J j ++ [i']) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J j ++ [i'])| =
                ∑ y ∈ Us, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
              refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun j _ => ?_))
              exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun i₁ _ i₂ _ he =>
                (List.cons.inj (List.append_cancel_left he)).1
            rw [heq]
            exact sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
              (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk Us fun y hy => by
                obtain ⟨j, hj, hy'⟩ := mem_biUnion.mp hy
                obtain ⟨j', _, rfl⟩ := mem_image.mp hy'
                have hjl := mem_range.mp hj
                refine ⟨?_,query_side _ _ _ (show j ≤ g by omega) j'⟩
                simp [SC.Phi.K4.chainPath]; omega
          exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left hUs (by norm_num))
        -- Non-chain shell part `≤ Δ` (pairwise distinct lengths `(k + 1) * Lblk`!)
        have hpart2 : ∑ k ∈ range m0, ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
            |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| ≤ Δ := by
          let Uq : Finset (Pos n) := (range m0).biUnion fun k =>
            ((leaves (PTree.full Lblk : PTree n)).erase (sChain k)).image fun s' => a_pos.take (k * Lblk) ++ s'
          have hdisj : Set.PairwiseDisjoint (range m0 : Set ℕ) (fun k =>
              ((leaves (PTree.full Lblk : PTree n)).erase (sChain k)).image fun s' => a_pos.take (k * Lblk) ++ s') := by
            intro k₁ hk₁ k₂ hk₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hy1
            obtain ⟨s₂, hs₂, he⟩ := mem_image.mp hy2
            have hl1 := (SC.Proj.mem_leaves_full Lblk s₁).mp (mem_of_mem_erase hs₁)
            have hl2 := (SC.Proj.mem_leaves_full Lblk s₂).mp (mem_of_mem_erase hs₂)
            have h1 : k₁ * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk₁).le
            have h2 : k₂ * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk₂).le
            have hlen := congrArg List.length he
            simp only [List.length_append, List.length_take, min_eq_left h1, min_eq_left h2, hl1, hl2] at hlen
            exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < Lblk) (by omega)).symm
          have heq : ∑ k ∈ range m0, ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
                |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| =
              ∑ y ∈ Uq, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ _ _ _ he =>
              List.append_cancel_left he
          rw [heq]
          exact sum_tv_diff_sparse hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 Lblk Uq fun y hy => by
              obtain ⟨k, hk, hy'⟩ := mem_biUnion.mp hy
              obtain ⟨s', hs', rfl⟩ := mem_image.mp hy'
              have hls := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
              have h1 : k * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk).le
              have h2 : (k + 1) * Lblk ≤ l := by
                rw [hl_eq]
                exact Nat.mul_le_mul_right Lblk (mem_range.mp hk)
              have hkl_add : k * Lblk + Lblk = (k + 1) * Lblk := by ring
              refine ⟨?_, query_shell D_r.J Lblk g (show k * Lblk ≤ l by omega)
                hla_le (mem_of_mem_erase hs')⟩
              simp only [List.length_append, List.length_take, min_eq_left h1, hls]
              omega
        linarith only [hpart1, hpart2]
      -- Combine Term 1 and Term 2 and convert `dpow ((1 - epsZ8/2) * l)` to `C_la times the early price`
      have hdp := dpow_la_le_early_pow hd ε h g
      dsimp only at hdp
      have hdp0 : 0 ≤ dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) := dpow_nonneg _ _
      have ha_len : a_pos.length = l := by simp [a_pos, SC.Phi.K4.chainPath]
      rw [ha_len] at hkQ
      have hT1 : |((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) -
            (tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) [])) * (1 - bv σu)| ≤
          2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
        rw [abs_mul]
        calc _ ≤ ((1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * (2 * Δ)) * 1 :=
              mul_le_mul (hdd.trans (mul_le_mul_of_nonneg_left hdd_sum (mul_nonneg (by positivity) hdp0)))
                (abs_one_sub_bv σu) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) hdp0) (mul_nonneg (by norm_num) hΔ0))
          _ = _ := by ring
      have hT2 : |(k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos -
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos) *
              yT (pN n) σu σ₁ a_pos| ≤
          3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
        rw [abs_mul]
        calc _ ≤ (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * (3 * Δ)) * 1 :=
              mul_le_mul (hkQ.trans (mul_le_mul_of_nonneg_left hkQ_sum (mul_nonneg (by positivity) hdp0)))
                (abs_yT_pN hd σu σ₁ a_pos) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) hdp0) (mul_nonneg (by norm_num) hΔ0))
          _ = _ := by ring
      have hsum12 := (abs_add_le _ _).trans (add_le_add hT1 hT2)
      have hcoef_le : 2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)) ≤
          1 + (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ))) := by linarith only
      calc _ ≤ (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ))) *
              dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
            linarith only [hsum12]
        _ ≤ (1 + (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)))) *
              (C_la hd ε * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g) * Δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hcoef_le hdp hdp0 (by positivity)) hΔ0
        _ = C_u6 hd ε h * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g * Δ := by unfold C_u6; dsimp only; rw [hLblk_eq]; ring

theorem u6_sparse {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index d x.t) (a : D6.Label d)
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ) (hr : 4 * (g + (plan hd Q ε h).block.Lblk +
      (plan hd Q ε h).block.bblk + 4) + 1 ≤ r) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤
      C_u6 hd ε h * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g *
        ∑ wy ∈ Jstop x w i T (D0.len d (D0.small hd ε)) g,
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact u6_sparse_succ hd Q ε h p x ht w hw hgood i a hphys hwgt g r hr

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
