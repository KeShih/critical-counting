import CritFPTAS.SCB26Lib

/-!
# SC-B26 node proof: `muPhi2_disint`

Proves `SCB26.N.muPhi2_disint` (`SCB26Nodes.lean:39`, `levels.md:3`, `d6phi3Final.lean:45-58`).
The four integration helpers are the public ones of `SCB26Lib` (review P5, 2026-12-25).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26
open CritFPTAS.SC.Phi

open CritFPTAS.SCB26.Lib (int_of_lintegral_le dens_measurable contLaw_isProb lintegral_muPhi2)

/-- Node proof for `muPhi2_disint` (`levels.md:3`, `d6phi3Final.lean:45-58`). -/
theorem muPhi2_disint_proof {d : ℕ} (hd : 2 ≤ d) : MuPhi2DisintStmt d := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: redraw spin `σ' = Hid2.spinRedraw`
    intro V _ _ K hK P X hℓ g B hB hg0 hgm hbound
    classical
    have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
    obtain ⟨hz0, hz1, -⟩ :=
      SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
    have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
    have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
    have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
      unfold Hid2.spinLaw; split_ifs
      · exact (N2.gibbsW_pos P hd σ).le
      · exact le_rfl
    have hν := contLaw_isProb (V := V) K hK X.St
    set ν := Hid2.contLaw (V := V) K X.St
    set G : Hid2.Hid K X → ℝ := fun η => g (Hid2.spinRedraw K X η) (phiEnv K X η)
    refine int_of_lintegral_le (Hid2.muPhi2 K P X) G hgm (fun η => hg0 _ _) hB ?_
    rw [lintegral_muPhi2 K hK P X G hgm]
    have hslice : ∀ σ' s ω, Measurable fun c : Hid2.Cont V X.St => ENNReal.ofReal (g σ' (s, ω, c)) := by
      intro σ' s ω
      have hemb : Measurable fun c : Hid2.Cont V X.St => ((∅, σ', s, ω, c) : Hid2.Hid K X) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      exact hgm.ennreal_ofReal.comp hemb
    have hpull : ∀ (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X),
        ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
          ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ' (s, ω, c)) ∂ν =
        ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
            ENNReal.ofReal (g σ' (s, ω, c)) ∂ν := by
      intro σ σ' s ω
      rw [ENNReal.ofReal_mul (hsp0 σ), mul_comm (ENNReal.ofReal (Hid2.spinLaw P σ)), mul_assoc]
      congr 1
      have hprod : Measurable fun c : Hid2.Cont V X.St =>
          N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ' (s, ω, c)) :=
        (dens_measurable K hK P X σ σ' s).mul (hslice σ' s ω)
      rw [← lintegral_const_mul _ hprod]
      refine lintegral_congr fun c => by ring
    change ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
        ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
          ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ' (s, ω, c)) ∂ν ≤ _
    simp_rw [hpull]
    -- reorder finite sums to put `ω` outside and push `σ, σ', s` inside `∫⁻ c`
    have hswap :
        ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
          ENNReal.ofReal (Hid2.z12Law K X ω) *
            ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ' (s, ω, c)) ∂ν =
        ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ∑ s : X.St → Bool, ∑ σ' : Finset V, ∑ σ : Finset V,
            ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ' (s, ω, c)) ∂ν := by
      calc ∑ σ, ∑ σ', ∑ s, ∑ ω, ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ' (s, ω, c)) ∂ν
          = ∑ ω, ∑ s, ∑ σ', ∑ σ, ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ' (s, ω, c)) ∂ν := by
            conv_lhs =>
              arg 2; ext σ; arg 2; ext σ'; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ => ?_
            conv_lhs =>
              arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ ω, ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∑ s, ∑ σ', ∑ σ, ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ' (s, ω, c)) ∂ν := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            congr 1
            have hm1 : ∀ s σ' σ, Measurable fun c =>
                ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                  ENNReal.ofReal (g σ' (s, ω, c)) := fun s σ' σ =>
              ((measurable_const.mul (dens_measurable K hK P X σ σ' s)).mul (hslice σ' s ω))
            rw [lintegral_finsetSum _ fun s _ =>
              Finset.measurable_sum _ fun σ' _ => Finset.measurable_sum _ fun σ _ => hm1 s σ' σ]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [lintegral_finsetSum _ fun σ' _ => Finset.measurable_sum _ fun σ _ => hm1 s σ' σ]
            refine Finset.sum_congr rfl fun σ' _ => ?_
            rw [lintegral_finsetSum _ fun σ _ => hm1 s σ' σ]
    rw [hswap]
    -- pointwise bound in `(ω, c)`
    have hpt : ∀ ω c, ∑ s : X.St → Bool, ∑ σ' : Finset V, ∑ σ : Finset V,
        ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
          ENNReal.ofReal (g σ' (s, ω, c)) ≤ ENNReal.ofReal B := by
      intro ω c
      have hinner : ∀ s σ', ∑ σ : Finset V,
          ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
            ENNReal.ofReal (g σ' (s, ω, c)) =
          ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
            ENNReal.ofReal (Hid2.spinLaw P σ' * g σ' (s, ω, c)) := by
        intro s σ'
        rw [← Finset.sum_mul]
        have hst0 := N2.statusLaw_nonneg hh01 X.stDart c.1 s
        have hsum_eq : ∑ σ : Finset V, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c =
            ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s * Hid2.spinLaw P σ') := by
          unfold N2.dens
          rw [Finset.sum_congr rfl fun σ _ => (ENNReal.ofReal_mul (hsp0 σ)).symm,
            ← ENNReal.ofReal_sum_of_nonneg fun σ _ =>
              mul_nonneg (hsp0 σ) (mul_nonneg hst0 (N2.redrawK_nonneg P hd _ _ _))]
          congr 1
          have hred := sum_spin_redraw P hd (Hid2.act P K.hProm c.1) σ'
          calc ∑ σ, Hid2.spinLaw P σ *
                (Hid2.statusLaw K.hProm X.stDart c.1 s *
                  Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ')
              = Hid2.statusLaw K.hProm X.stDart c.1 s *
                  ∑ σ, Hid2.spinLaw P σ * Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
            _ = Hid2.statusLaw K.hProm X.stDart c.1 s * Hid2.spinLaw P σ' := by rw [hred]
        rw [hsum_eq, ENNReal.ofReal_mul hst0, mul_assoc, ENNReal.ofReal_mul (hsp0 σ')]
      simp_rw [hinner]
      have hs_le : ∀ s : X.St → Bool,
          ∑ σ' : Finset V, ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
            ENNReal.ofReal (Hid2.spinLaw P σ' * g σ' (s, ω, c)) ≤
          ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) * ENNReal.ofReal B := by
        intro s
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun σ' _ =>
          mul_nonneg (hsp0 σ') (hg0 σ' (s, ω, c))]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hbound (s, ω, c))) zero_le
      calc ∑ s : X.St → Bool, ∑ σ' : Finset V,
            ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
              ENNReal.ofReal (Hid2.spinLaw P σ' * g σ' (s, ω, c))
          ≤ ∑ s : X.St → Bool,
              ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) * ENNReal.ofReal B :=
            Finset.sum_le_sum fun s _ => hs_le s
        _ = ENNReal.ofReal (∑ s : X.St → Bool, Hid2.statusLaw K.hProm X.stDart c.1 s) *
              ENNReal.ofReal B := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun s _ =>
              N2.statusLaw_nonneg hh01 X.stDart c.1 s]
        _ = ENNReal.ofReal B := by rw [N2.statusLaw_sum, ENNReal.ofReal_one, one_mul]
    calc ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ∑ s : X.St → Bool, ∑ σ' : Finset V, ∑ σ : Finset V,
            ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ' (s, ω, c)) ∂ν
        ≤ ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
            ∫⁻ _c, ENNReal.ofReal B ∂ν :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (lintegral_mono (hpt ω)) zero_le
      _ = ENNReal.ofReal (∑ ω : Hid2.Z12Om K X, Hid2.z12Law K X ω) * ENNReal.ofReal B := by
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun ω _ => hz0' ω]
      _ = ENNReal.ofReal B := by rw [hz1', ENNReal.ofReal_one, one_mul]
  · -- Part 2: original spin `σ = Hid2.spin`
    intro V _ _ K hK P X hℓ g B hB hg0 hgm hbound
    classical
    have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
    obtain ⟨hz0, hz1, -⟩ :=
      SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
    have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
    have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
    have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
      unfold Hid2.spinLaw; split_ifs
      · exact (N2.gibbsW_pos P hd σ).le
      · exact le_rfl
    have hν := contLaw_isProb (V := V) K hK X.St
    set ν := Hid2.contLaw (V := V) K X.St
    set G : Hid2.Hid K X → ℝ := fun η => g (Hid2.spin K X η) (phiEnv K X η)
    refine int_of_lintegral_le (Hid2.muPhi2 K P X) G hgm (fun η => hg0 _ _) hB ?_
    rw [lintegral_muPhi2 K hK P X G hgm]
    have hslice : ∀ σ s ω, Measurable fun c : Hid2.Cont V X.St => ENNReal.ofReal (g σ (s, ω, c)) := by
      intro σ s ω
      have hemb : Measurable fun c : Hid2.Cont V X.St => ((σ, ∅, s, ω, c) : Hid2.Hid K X) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      exact hgm.ennreal_ofReal.comp hemb
    have hpull : ∀ (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X),
        ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
          ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ (s, ω, c)) ∂ν =
        ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
            ENNReal.ofReal (g σ (s, ω, c)) ∂ν := by
      intro σ σ' s ω
      rw [ENNReal.ofReal_mul (hsp0 σ), mul_comm (ENNReal.ofReal (Hid2.spinLaw P σ)), mul_assoc]
      congr 1
      have hprod : Measurable fun c : Hid2.Cont V X.St =>
          N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ (s, ω, c)) :=
        (dens_measurable K hK P X σ σ' s).mul (hslice σ s ω)
      rw [← lintegral_const_mul _ hprod]
      refine lintegral_congr fun c => by ring
    change ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
        ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
          ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (g σ (s, ω, c)) ∂ν ≤ _
    simp_rw [hpull]
    have hswap :
        ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool, ∑ ω : Hid2.Z12Om K X,
          ENNReal.ofReal (Hid2.z12Law K X ω) *
            ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ (s, ω, c)) ∂ν =
        ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ∑ s : X.St → Bool, ∑ σ : Finset V, ∑ σ' : Finset V,
            ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ (s, ω, c)) ∂ν := by
      calc ∑ σ, ∑ σ', ∑ s, ∑ ω, ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ (s, ω, c)) ∂ν
          = ∑ ω, ∑ s, ∑ σ, ∑ σ', ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ (s, ω, c)) ∂ν := by
            conv_lhs =>
              arg 2; ext σ; arg 2; ext σ'; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ => ?_
            conv_lhs =>
              arg 2; ext σ; rw [Finset.sum_comm]
            exact Finset.sum_comm
        _ = ∑ ω, ENNReal.ofReal (Hid2.z12Law K X ω) *
              ∑ s, ∑ σ, ∑ σ', ∫⁻ c, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                ENNReal.ofReal (g σ (s, ω, c)) ∂ν := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            congr 1
            have hm1 : ∀ s σ σ', Measurable fun c =>
                ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
                  ENNReal.ofReal (g σ (s, ω, c)) := fun s σ σ' =>
              ((measurable_const.mul (dens_measurable K hK P X σ σ' s)).mul (hslice σ s ω))
            rw [lintegral_finsetSum _ fun s _ =>
              Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun σ' _ => hm1 s σ σ']
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [lintegral_finsetSum _ fun σ _ => Finset.measurable_sum _ fun σ' _ => hm1 s σ σ']
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [lintegral_finsetSum _ fun σ' _ => hm1 s σ σ']
    rw [hswap]
    have hpt : ∀ ω c, ∑ s : X.St → Bool, ∑ σ : Finset V, ∑ σ' : Finset V,
        ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
          ENNReal.ofReal (g σ (s, ω, c)) ≤ ENNReal.ofReal B := by
      intro ω c
      have hinner : ∀ s σ, ∑ σ' : Finset V,
          ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
            ENNReal.ofReal (g σ (s, ω, c)) =
          ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
            ENNReal.ofReal (Hid2.spinLaw P σ * g σ (s, ω, c)) := by
        intro s σ
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        by_cases hi : σ ∈ indepSets P.G P.S
        · have hst0 := N2.statusLaw_nonneg hh01 X.stDart c.1 s
          have hsum_d : ∑ σ' : Finset V, N2.dens K P X σ σ' s c =
              ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) := by
            unfold N2.dens
            rw [← ENNReal.ofReal_sum_of_nonneg fun σ' _ =>
              mul_nonneg hst0 (N2.redrawK_nonneg P hd _ _ _), ← Finset.mul_sum,
              N2.redrawK_sum P hd _ hi, mul_one]
          rw [hsum_d, ENNReal.ofReal_mul (hsp0 σ)]
          ring
        · have h0 : Hid2.spinLaw P σ = 0 := by unfold Hid2.spinLaw; rw [if_neg hi]
          simp [h0]
      simp_rw [hinner]
      have hs_le : ∀ s : X.St → Bool,
          ∑ σ : Finset V, ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
            ENNReal.ofReal (Hid2.spinLaw P σ * g σ (s, ω, c)) ≤
          ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) * ENNReal.ofReal B := by
        intro s
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun σ _ =>
          mul_nonneg (hsp0 σ) (hg0 σ (s, ω, c))]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hbound (s, ω, c))) zero_le
      calc ∑ s : X.St → Bool, ∑ σ : Finset V,
            ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) *
              ENNReal.ofReal (Hid2.spinLaw P σ * g σ (s, ω, c))
          ≤ ∑ s : X.St → Bool,
              ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) * ENNReal.ofReal B :=
            Finset.sum_le_sum fun s _ => hs_le s
        _ = ENNReal.ofReal (∑ s : X.St → Bool, Hid2.statusLaw K.hProm X.stDart c.1 s) *
              ENNReal.ofReal B := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun s _ =>
              N2.statusLaw_nonneg hh01 X.stDart c.1 s]
        _ = ENNReal.ofReal B := by rw [N2.statusLaw_sum, ENNReal.ofReal_one, one_mul]
    calc ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
          ∫⁻ c, ∑ s : X.St → Bool, ∑ σ : Finset V, ∑ σ' : Finset V,
            ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c *
              ENNReal.ofReal (g σ (s, ω, c)) ∂ν
        ≤ ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.z12Law K X ω) *
            ∫⁻ _c, ENNReal.ofReal B ∂ν :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (lintegral_mono (hpt ω)) zero_le
      _ = ENNReal.ofReal (∑ ω : Hid2.Z12Om K X, Hid2.z12Law K X ω) * ENNReal.ofReal B := by
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun ω _ => hz0' ω]
      _ = ENNReal.ofReal B := by rw [hz1', ENNReal.ofReal_one, one_mul]
  · -- Part 3: `Hid2.withA20` finite atom lift
    intro H A _ _ _ _ μ wA G B hB hw0 hw1 hG0 hGa
    have hmap_int : ∀ a : A, Integrable G (μ.map fun η : H => (η, a)) := fun a =>
      (measurableEmbedding_prod_mk_right a).integrable_map_iff.2 (hGa a).1
    have hcomp_int : ∀ a ∈ (Finset.univ : Finset A),
        Integrable G (ENNReal.ofReal (wA a) • μ.map fun η : H => (η, a)) := fun a _ =>
      (hmap_int a).smul_measure ENNReal.ofReal_ne_top
    have hint : Integrable G (Hid2.withA20 μ wA) := by
      rw [Hid2.withA20]
      exact integrable_finsetSum_measure.2 hcomp_int
    refine ⟨hint, ?_⟩
    rw [Hid2.withA20, integral_finsetSum_measure hcomp_int]
    have hterm : ∀ a : A, ∫ p, G p ∂(ENNReal.ofReal (wA a) • μ.map fun η : H => (η, a)) ≤
        wA a * B := by
      intro a
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 a), smul_eq_mul,
        integral_map (measurableEmbedding_prod_mk_right a).measurable.aemeasurable
          (hmap_int a).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (hGa a).2 (hw0 a)
    calc ∑ a : A, ∫ p, G p ∂(ENNReal.ofReal (wA a) • μ.map fun η : H => (η, a))
        ≤ ∑ a : A, wA a * B := Finset.sum_le_sum fun a _ => hterm a
      _ = (∑ a : A, wA a) * B := by rw [← Finset.sum_mul]
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hw1 hB
      _ = B := one_mul B

end CritFPTAS.SCB26.N
