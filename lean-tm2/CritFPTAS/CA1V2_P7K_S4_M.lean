import CritFPTAS.KIDN_unmatched_vanish

/-!
# CA-1 v2, P7K, Step 4 (measure part). Conditional centering under `Hid2.muPhi2`

`phys_pair_zero`: a function on the hidden sample space has zero `muPhi2` integral if it
vanishes when the site `y` is inactive and, at every fixed redraw, status table, trials and
continuous coordinates with `y` active, its two values at `σ` and `σ ∪ {y}` cancel against the
Gibbs weights (projection.md:175–176: "Given the inactive spins the active spins are
independent with the single-site laws used in `D_z`"). The proof follows
`SC.KID.unmatched_physical_integral_zero` (KIDN_unmatched_vanish.lean:123) with the pairing
taken as the hypothesis, so no product form `D_z · C` and no integrability is assumed. The
redraw kernel is invariant under the pairing exactly because `y ∈ Hid2.act`.

The auxiliary half (phases) is `SC.KID.unmatched_aux_integral_zero`, used as is.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset MeasureTheory
open CritFPTAS.SC.Phi

set_option maxHeartbeats 1600000

/-- Pair the subsets without `y` with their insertions. -/
theorem sum_pair {V : Type} [Fintype V] [DecidableEq V] (y : V) (g : Finset V → ℂ) :
    ∑ σ : Finset V, g σ =
      ∑ σ ∈ univ.filter (fun σ : Finset V => y ∉ σ), (g σ + g (insert y σ)) := by
  classical
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun σ : Finset V => y ∉ σ)]
  congr 1
  symm
  refine Finset.sum_nbij' (fun σ => insert y σ) (fun σ => σ.erase y) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ hσ
    exact Finset.erase_insert (mem_filter.mp hσ).2
  · intro σ hσ
    exact Finset.insert_erase (by simpa using (mem_filter.mp hσ).2)
  · intro σ _
    rfl

/-- Inserting an active site does not change the inactive part, hence not the redraw. -/
theorem redrawK_insert {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {A : Finset V} {y : V} (hy : y ∈ A) (σ σ' : Finset V) :
    Hid2.redrawK P A (insert y σ) σ' = Hid2.redrawK P A σ σ' := by
  have hsets : insert y σ \ A = σ \ A := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨(rfl | hv), hvA⟩
      · exact False.elim (hvA hy)
      · exact ⟨hv, hvA⟩
    · rintro ⟨hv, hvA⟩
      exact ⟨Or.inr hv, hvA⟩
  unfold Hid2.redrawK
  rw [hsets]

/-- **Physical centering under `muPhi2`.** -/
theorem phys_pair_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (y : V) (Φ : Hid2.Hid K X → ℂ)
    (hs : ∀ σ σ' s ω c, Hid2.statusLaw K.hProm X.stDart c.1 s ≠ 0 →
      y ∉ Hid2.act P K.hProm c.1 → Φ (σ, σ', s, ω, c) = 0)
    (hp : ∀ σ σ' s ω c, y ∉ σ → Hid2.statusLaw K.hProm X.stDart c.1 s ≠ 0 →
      y ∈ Hid2.act P K.hProm c.1 → Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' ≠ 0 →
      (Hid2.spinLaw P σ : ℂ) * Φ (σ, σ', s, ω, c) +
        (Hid2.spinLaw P (insert y σ) : ℂ) * Φ (insert y σ, σ', s, ω, c) = 0) :
    ∫ η, Φ η ∂(Hid2.muPhi2 K P X) = 0 := by
  classical
  by_cases hInt : Integrable Φ (Hid2.muPhi2 K P X)
  swap
  · exact integral_undef hInt
  obtain ⟨hz0, _, -⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1
    (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
    unfold Hid2.spinLaw
    split_ifs
    · exact (SC.Phi.N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  rw [SC.Phi.N2.integral_decomp hInt, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ' _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ω _
  conv_lhs => arg 2; ext σ; rw [SC.Phi.N2.cw_eq σ ω (hz0 ω), ENNReal.toReal_ofReal (hsp0 σ)]
  by_cases hzw : Hid2.z12Law K X ω = 0
  · simp [hzw]
  have hsumint : ∀ σ : Finset V, Integrable (fun c : Hid2.Cont V X.St =>
      ((Hid2.spinLaw P σ * (SC.Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
        Φ (SC.Phi.N2.mkH K X σ σ' s ω c)) (Hid2.contLaw K X.St) := by
    intro σ
    by_cases hsp : Hid2.spinLaw P σ = 0
    · simp only [hsp, zero_mul, Complex.ofReal_zero]
      exact integrable_zero _ _ _
    · have hc0 : ENNReal.ofReal (SC.Phi.N2.wt K P X σ ω) ≠ 0 := by
        unfold SC.Phi.N2.wt
        exact (ENNReal.ofReal_pos.mpr (mul_pos
          (lt_of_le_of_ne (hsp0 σ) (Ne.symm hsp))
          (lt_of_le_of_ne (hz0 ω) (Ne.symm hzw)))).ne'
      have hb := SC.Phi.N2.integrable_comp_of hInt σ σ' s ω hc0
      rw [integrable_withDensity_iff_integrable_smul'
        (SC.KID.unmatched_dens_measurable K hK P X σ σ' s)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
      simpa only [Function.comp_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
        hb.const_mul ((Hid2.spinLaw P σ : ℝ) : ℂ)
  have hpoint : ∀ c : Hid2.Cont V X.St,
      ∑ σ : Finset V, ((Hid2.spinLaw P σ * (SC.Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
        Φ (SC.Phi.N2.mkH K X σ σ' s ω c) = 0 := by
    intro c
    have hred : ∀ σ : Finset V, (SC.Phi.N2.dens K P X σ σ' s c).toReal =
        Hid2.statusLaw K.hProm X.stDart c.1 s *
          Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' := by
      intro σ
      unfold SC.Phi.N2.dens
      rw [ENNReal.toReal_ofReal]
      exact mul_nonneg (SC.Phi.N2.statusLaw_nonneg hK.2.2.2.2.2.2.2.1 X.stDart c.1 s)
        (SC.Phi.N2.redrawK_nonneg P hd _ _ _)
    simp_rw [hred]
    by_cases hst : Hid2.statusLaw K.hProm X.stDart c.1 s = 0
    · simp [hst]
    rw [sum_pair y]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hyσ : y ∉ σ := (mem_filter.mp hσ).2
    change ((Hid2.spinLaw P σ * (Hid2.statusLaw K.hProm X.stDart c.1 s *
          Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ') : ℝ) : ℂ) * Φ (σ, σ', s, ω, c) +
        ((Hid2.spinLaw P (insert y σ) * (Hid2.statusLaw K.hProm X.stDart c.1 s *
          Hid2.redrawK P (Hid2.act P K.hProm c.1) (insert y σ) σ') : ℝ) : ℂ) *
            Φ (insert y σ, σ', s, ω, c) = 0
    by_cases hyA : y ∈ Hid2.act P K.hProm c.1
    · rw [redrawK_insert P hyA σ σ']
      by_cases hrd : Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' = 0
      · simp [hrd]
      · have hpair := hp σ σ' s ω c hyσ hst hyA hrd
        calc _ = ((Hid2.statusLaw K.hProm X.stDart c.1 s *
                Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' : ℝ) : ℂ) *
              ((Hid2.spinLaw P σ : ℂ) * Φ (σ, σ', s, ω, c) +
                (Hid2.spinLaw P (insert y σ) : ℂ) * Φ (insert y σ, σ', s, ω, c)) := by
              push_cast
              ring
          _ = 0 := by rw [hpair, mul_zero]
    · rw [hs σ σ' s ω c hst hyA, hs (insert y σ) σ' s ω c hst hyA]
      ring
  calc
    ∑ σ : Finset V, (((Hid2.spinLaw P σ * Hid2.z12Law K X ω : ℝ) : ℂ) *
          ∫ c, Φ (SC.Phi.N2.mkH K X σ σ' s ω c) ∂(SC.Phi.N2.nuD K P X σ σ' s)) =
        (Hid2.z12Law K X ω : ℂ) * ∑ σ : Finset V,
          ∫ c, ((Hid2.spinLaw P σ * (SC.Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
            Φ (SC.Phi.N2.mkH K X σ σ' s ω c) ∂(Hid2.contLaw K X.St) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      unfold SC.Phi.N2.nuD
      rw [integral_withDensity_eq_integral_toReal_smul
        (SC.KID.unmatched_dens_measurable K hK P X σ σ' s)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      rw [show (fun c : Hid2.Cont V X.St =>
          (Hid2.spinLaw P σ : ℂ) * ((SC.Phi.N2.dens K P X σ σ' s c).toReal : ℂ) *
            Φ (SC.Phi.N2.mkH K X σ σ' s ω c)) =
          (fun c => (Hid2.spinLaw P σ : ℂ) * (((SC.Phi.N2.dens K P X σ σ' s c).toReal : ℂ) *
            Φ (SC.Phi.N2.mkH K X σ σ' s ω c))) from funext fun c => by rw [mul_assoc]]
      rw [integral_const_mul]
      ring
    _ = (Hid2.z12Law K X ω : ℂ) * ∫ c, ∑ σ : Finset V,
          ((Hid2.spinLaw P σ * (SC.Phi.N2.dens K P X σ σ' s c).toReal : ℝ) : ℂ) *
            Φ (SC.Phi.N2.mkH K X σ σ' s ω c) ∂(Hid2.contLaw K X.St) := by
      rw [integral_finsetSum _ fun σ _ => hsumint σ]
    _ = 0 := by simp only [hpoint, integral_zero, mul_zero]

end CritFPTAS.CA1V2J.P7K.S4
end
