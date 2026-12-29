import CritFPTAS.d6phi3Defs

/-!
# Node proof `redraw_law_given_status` (d6phi3; frozen statement in `d6phi3Nodes`, sha256 in the
design log)

Proves the frozen node **REDRAW-LAW** (D3-8 = D6-LV4) verbatim in namespace `CritFPTAS.SC.Phi.N3`.
Imports only the sorry-free `d6phi3Defs`.

Proof.  `muPhi2` is a finite sum, over the discrete coordinates `(σ, σ′, s, ω)`, of the weight
`μ(σ) z(ω)` times the pushforward of the continuous law with the `u`-dependent density
`status(u, s) · K_{𝒜(u)}(σ, σ′)` (`N2.muPhi2_eq`).  On the event `{σ′ = τ, status = s, (u,ρ,θ) ∈ B}`
the `(σ′, s)` sums collapse, the `ω` sum is one (`SC.Z12.z12_law`), and pointwise in `(u, ρ, θ)`
`Σ_σ μ(σ) K(σ, τ) = μ(τ)` (`sum_spin_redraw`, the heat-bath step); on the event
`{status = s, (u,ρ,θ) ∈ B}` the redraw kernel has mass one in `σ′` (`N2.redrawK_sum`) and `Σ μ = 1`.
Both sides are then `μ(τ) ∫_B status(u, s)`.

Reused (exact names): `SC.Phi.N2.muPhi2_eq`, `N2.dens`, `N2.statusLaw_nonneg`, `N2.redrawK_nonneg`,
`N2.redrawK_sum`, `N2.gibbsW_pos`, `N2.act_measurable` (root `d6phi2N_muPhi2_isProb`);
`sum_spin_redraw` (`d6phi3Defs`); `SC.Z12.z12_law`, `AH.sum_gibbsW` (root); Mathlib
`Measure.map_apply`, `withDensity_apply`, `lintegral_finsetSum`, `lintegral_const_mul`,
`ENNReal.ofReal_mul`, `ENNReal.ofReal_sum_of_nonneg`, `Set.Finite.measurableSet`,
`measurable_of_finite`.
-/

namespace CritFPTAS.SC.Phi.N3

open MeasureTheory Finset

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- **Node REDRAW-LAW** (proved; frozen statement in `d6phi3Nodes`). -/
theorem redraw_law_given_status (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (hd : 2 ≤ d) (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (τ : Finset V)
    (s : X.St → Bool) (B : Set (Hid2.Cont V X.St)) (hB : MeasurableSet B) :
    Hid2.muPhi2 K P X
        {η | Hid2.spinRedraw K X η = τ ∧ Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} =
      ENNReal.ofReal (Hid2.spinLaw P τ) *
        Hid2.muPhi2 K P X {η | Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} := by
  classical
  have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hhm : Measurable K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  obtain ⟨hz0, hz1, -⟩ :=
    SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
  set ν := Hid2.contLaw (V := V) K X.St with hν
  -- the status factor and its measurability
  have hstm : Measurable fun c : Hid2.Cont V X.St =>
      ENNReal.ofReal (Hid2.statusLaw K.hProm X.stDart c.1 s) := by
    refine Measurable.ennreal_ofReal ?_
    unfold Hid2.statusLaw
    refine Finset.measurable_prod _ fun i _ => ?_
    by_cases hs : s i
    · simp only [hs, if_true]
      exact hhm.comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [hs, Bool.false_eq_true, if_false]
      exact measurable_const.sub (hhm.comp ((measurable_pi_apply _).comp measurable_fst))
  set st : Hid2.Cont V X.St → ℝ := fun c => Hid2.statusLaw K.hProm X.stDart c.1 s with hst
  have hst0 : ∀ c, 0 ≤ st c := fun c => N2.statusLaw_nonneg hh01 _ _ _
  have hfm : ∀ σ σ' s', Measurable (N2.dens K P X σ σ' s') := by
    intro σ σ' s'
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
    · change Measurable (fun c : Hid2.Cont V X.St => Hid2.statusLaw K.hProm X.stDart c.1 s')
      unfold Hid2.statusLaw
      refine Finset.measurable_prod _ fun i _ => ?_
      by_cases hs : s' i
      · simp only [hs, if_true]
        exact hhm.comp ((measurable_pi_apply _).comp measurable_fst)
      · simp only [hs, Bool.false_eq_true, if_false]
        exact measurable_const.sub (hhm.comp ((measurable_pi_apply _).comp measurable_fst))
    · exact (measurable_of_finite (fun A : Finset V => Hid2.redrawK P A σ σ')).comp
        ((N2.act_measurable P hhm).comp measurable_fst)
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := by
    intro σ; unfold Hid2.spinLaw; split_ifs
    · exact (N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  have hsp1 : ∑ σ : Finset V, Hid2.spinLaw P σ = 1 := by
    unfold Hid2.spinLaw
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact AH.sum_gibbsW P hd
  -- the ω-sum of the weights
  have hω : ∀ σ : Finset V, ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) =
      ENNReal.ofReal (Hid2.spinLaw P σ) := by
    intro σ
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hsp0 σ) (hz0' ω), ← Finset.mul_sum,
      hz1', mul_one]
  -- evaluation of `muPhi2` on an event of the discrete coordinates `(σ′, s)` and of `(u, ρ, θ)`
  have heval : ∀ Q : Finset V → (X.St → Bool) → Prop,
      Hid2.muPhi2 K P X {η | Q η.2.1 η.2.2.1 ∧ η.2.2.2.2 ∈ B} =
        ∑ σ, ∑ σ', ∑ s', ENNReal.ofReal (Hid2.spinLaw P σ) *
          (if Q σ' s' then ∫⁻ c in B, N2.dens K P X σ σ' s' c ∂ν else 0) := by
    intro Q
    have hms : MeasurableSet {η : Hid2.Hid K X | Q η.2.1 η.2.2.1 ∧ η.2.2.2.2 ∈ B} := by
      have h1 : MeasurableSet {p : Finset V × (X.St → Bool) | Q p.1 p.2} :=
        (Set.toFinite _).measurableSet
      have hmap : Measurable fun η : Hid2.Hid K X => ((η.2.1, η.2.2.1) : Finset V × (X.St → Bool)) :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have h2 : MeasurableSet ((fun η : Hid2.Hid K X => η.2.2.2.2) ⁻¹' B) :=
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) hB
      exact (hmap h1).inter h2
    rw [N2.muPhi2_eq]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ =>
      Finset.sum_congr rfl fun s' _ => ?_
    have hg : ∀ ω : Hid2.Z12Om K X,
        Measurable fun c : Hid2.Cont V X.St => ((σ, σ', s', ω, c) : Hid2.Hid K X) := fun ω =>
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    have hpre : ∀ ω : Hid2.Z12Om K X,
        (((ν.withDensity (N2.dens K P X σ σ' s')).map
          (fun c => ((σ, σ', s', ω, c) : Hid2.Hid K X))) {η | Q η.2.1 η.2.2.1 ∧ η.2.2.2.2 ∈ B}) =
        if Q σ' s' then ∫⁻ c in B, N2.dens K P X σ σ' s' c ∂ν else 0 := by
      intro ω
      rw [Measure.map_apply (hg ω) hms]
      by_cases hq : Q σ' s'
      · have e : (fun c => ((σ, σ', s', ω, c) : Hid2.Hid K X)) ⁻¹'
            {η | Q η.2.1 η.2.2.1 ∧ η.2.2.2.2 ∈ B} = B := by
          ext c; simp [hq]
        rw [e, withDensity_apply _ hB, if_pos hq]
      · have e : (fun c => ((σ, σ', s', ω, c) : Hid2.Hid K X)) ⁻¹'
            {η | Q η.2.1 η.2.2.1 ∧ η.2.2.2.2 ∈ B} = ∅ := by
          ext c; simp [hq]
        rw [e, measure_empty, if_neg hq]
    rw [Finset.sum_congr rfl fun ω _ => by rw [hpre ω], ← Finset.sum_mul, hω]
  -- the two events
  have hL : Hid2.muPhi2 K P X
      {η | Hid2.spinRedraw K X η = τ ∧ Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} =
      ∑ σ, ENNReal.ofReal (Hid2.spinLaw P σ) * ∫⁻ c in B, N2.dens K P X σ τ s c ∂ν := by
    have e : {η : Hid2.Hid K X | Hid2.spinRedraw K X η = τ ∧ Hid2.status K X η = s ∧
        Hid3.cont K X η ∈ B} = {η | (η.2.1 = τ ∧ η.2.2.1 = s) ∧ η.2.2.2.2 ∈ B} := by
      ext η; simp [Hid2.spinRedraw, Hid2.status, Hid3.cont, and_assoc]
    rw [e, heval (fun σ' s' => σ' = τ ∧ s' = s)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single τ (fun σ' _ hne => by simp [hne]) (by simp),
      Finset.sum_eq_single s (fun s' _ hne => by simp [hne]) (by simp)]
    simp
  have hR : Hid2.muPhi2 K P X {η | Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} =
      ∑ σ, ∑ σ', ENNReal.ofReal (Hid2.spinLaw P σ) * ∫⁻ c in B, N2.dens K P X σ σ' s c ∂ν := by
    have e : {η : Hid2.Hid K X | Hid2.status K X η = s ∧ Hid3.cont K X η ∈ B} =
        {η | η.2.2.1 = s ∧ η.2.2.2.2 ∈ B} := by
      ext η; simp [Hid2.status, Hid3.cont]
    rw [e, heval (fun _ s' => s' = s)]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
    rw [Finset.sum_eq_single s (fun s' _ hne => by simp [hne]) (by simp)]
    simp
  -- pointwise identities in `(u, ρ, θ)`
  have hptL : ∀ c, ∑ σ, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ τ s c =
      ENNReal.ofReal (Hid2.spinLaw P τ) * ENNReal.ofReal (st c) := by
    intro c
    unfold N2.dens
    rw [Finset.sum_congr rfl fun σ _ => (ENNReal.ofReal_mul (hsp0 σ)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun σ _ =>
        mul_nonneg (hsp0 σ) (mul_nonneg (hst0 c) (N2.redrawK_nonneg P hd _ _ _)),
      ← ENNReal.ofReal_mul (hsp0 τ)]
    congr 1
    have := sum_spin_redraw P hd (Hid2.act P K.hProm c.1) τ
    calc ∑ σ, Hid2.spinLaw P σ *
          (Hid2.statusLaw K.hProm X.stDart c.1 s * Hid2.redrawK P (Hid2.act P K.hProm c.1) σ τ)
        = st c * ∑ σ, Hid2.spinLaw P σ * Hid2.redrawK P (Hid2.act P K.hProm c.1) σ τ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_; simp only [hst]; ring
      _ = Hid2.spinLaw P τ * st c := by rw [this]; ring
  have hptR : ∀ c, ∑ σ, ∑ σ', ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c =
      ENNReal.ofReal (st c) := by
    intro c
    have hσ : ∀ σ : Finset V, ∑ σ', ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c =
        ENNReal.ofReal (Hid2.spinLaw P σ) * ENNReal.ofReal (st c) := by
      intro σ
      rw [← Finset.mul_sum]
      by_cases hi : σ ∈ indepSets P.G P.S
      · congr 1
        unfold N2.dens
        rw [← ENNReal.ofReal_sum_of_nonneg fun σ' _ =>
          mul_nonneg (hst0 c) (N2.redrawK_nonneg P hd _ _ _), ← Finset.mul_sum,
          N2.redrawK_sum P hd _ hi, mul_one]
      · have h0 : Hid2.spinLaw P σ = 0 := by unfold Hid2.spinLaw; rw [if_neg hi]
        rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun σ _ => hσ σ, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun σ _ => hsp0 σ, hsp1, ENNReal.ofReal_one, one_mul]
  -- assemble
  rw [hL, hR]
  have hLi : ∑ σ, ENNReal.ofReal (Hid2.spinLaw P σ) * ∫⁻ c in B, N2.dens K P X σ τ s c ∂ν =
      ∫⁻ c in B, ∑ σ, ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ τ s c ∂ν := by
    rw [lintegral_finsetSum _ fun σ _ => (hfm σ τ s).const_mul _]
    exact Finset.sum_congr rfl fun σ _ => (lintegral_const_mul _ (hfm σ τ s)).symm
  have hRi : ∑ σ, ∑ σ', ENNReal.ofReal (Hid2.spinLaw P σ) * ∫⁻ c in B, N2.dens K P X σ σ' s c ∂ν =
      ∫⁻ c in B, ∑ σ, ∑ σ', ENNReal.ofReal (Hid2.spinLaw P σ) * N2.dens K P X σ σ' s c ∂ν := by
    rw [lintegral_finsetSum _ fun σ _ =>
      Finset.measurable_sum _ fun σ' _ => (hfm σ σ' s).const_mul _]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_finsetSum _ fun σ' _ => (hfm σ σ' s).const_mul _]
    exact Finset.sum_congr rfl fun σ' _ => (lintegral_const_mul _ (hfm σ σ' s)).symm
  rw [hLi, hRi]
  simp_rw [hptL, hptR]
  exact lintegral_const_mul _ hstm

end CritFPTAS.SC.Phi.N3
