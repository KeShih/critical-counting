import CritFPTAS.d6phi2N_muPhi2_isProb

/-!
# Node proof `phi2_z12_integrated` (d6phi2; frozen statement in `d6phi2Nodes`)

Proves the frozen node verbatim in namespace `CritFPTAS.SC.Phi.N2` (the assembly restates it).
Imports the sorry-free `d6phi2Defs` and the sorry-free node file `d6phi2N_muPhi2_isProb` (for `dens`,
`muPhi2_eq`, `gibbsW_pos`).  Method: the hidden law is a finite mixture over the discrete coordinates
of pushforwards under measurable embeddings (`measurableEmbedding_prodMk_left`), so integrals
decompose (`integral_finsetSum_measure`, `integral_smul_measure`, `MeasurableEmbedding.integral_map`);
Φ's integrand is affine in the (Z12) coefficient of each placement (`wFun_eq`, `phiPolyW_sum`), and it
reads the trials only there (`Hf_drop`, by definition).

Statement review (2026-12-23): the node statement is unchanged; the (Z12) factor now reads the
record's physical codes on the path (`Vl.rdCode p I`, `Vl.emCode p I`), the only change here (`zf`).
-/

namespace CritFPTAS.SC.Phi.N2

open MeasureTheory Finset

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

section Decomp

variable (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)

/-- The coordinate embedding of the continuous part at fixed discrete coordinates. -/
def mkH (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X) (c : Hid2.Cont V X.St) :
    Hid2.Hid K X := (σ, σ', s, ω, c)

theorem mkH_emb (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X) :
    MeasurableEmbedding (mkH K X σ σ' s ω) :=
  (measurableEmbedding_prodMk_left σ).comp ((measurableEmbedding_prodMk_left σ').comp
    ((measurableEmbedding_prodMk_left s).comp (measurableEmbedding_prodMk_left ω)))

/-- The component law of the continuous part. -/
noncomputable abbrev nuD (σ σ' : Finset V) (s : X.St → Bool) : Measure (Hid2.Cont V X.St) :=
  (Hid2.contLaw (V := V) K X.St).withDensity (dens K P X σ σ' s)

/-- The weight of a discrete coordinate. -/
noncomputable def wt (σ : Finset V) (ω : Hid2.Z12Om K X) : ℝ := Hid2.spinLaw P σ * Hid2.z12Law K X ω

theorem wt_nonneg (hK : K.Ok) (hd : 2 ≤ d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (σ : Finset V)
    (ω : Hid2.Z12Om K X) : 0 ≤ wt K P X σ ω := by
  obtain ⟨hz0, -, -⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
  refine mul_nonneg ?_ (hz0 ω)
  unfold Hid2.spinLaw; split_ifs
  · exact (gibbsW_pos P hd σ).le
  · exact le_rfl

theorem muPhi2_eq' : Hid2.muPhi2 K P X = ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool,
    ∑ ω : Hid2.Z12Om K X, ENNReal.ofReal (wt K P X σ ω) •
      (nuD K P X σ σ' s).map (mkH K X σ σ' s ω) := muPhi2_eq K P X

variable {K P X}

theorem integrable_comp_of {φ : Hid2.Hid K X → ℂ} (hφ : Integrable φ (Hid2.muPhi2 K P X))
    (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X)
    (hc0 : ENNReal.ofReal (wt K P X σ ω) ≠ 0) :
    Integrable (φ ∘ mkH K X σ σ' s ω) (nuD K P X σ σ' s) := by
  rw [muPhi2_eq'] at hφ
  have h1 := integrable_finsetSum_measure.1 hφ σ (mem_univ _)
  have h2 := integrable_finsetSum_measure.1 h1 σ' (mem_univ _)
  have h3 := integrable_finsetSum_measure.1 h2 s (mem_univ _)
  have h4 := integrable_finsetSum_measure.1 h3 ω (mem_univ _)
  rw [integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
    (mkH_emb K X σ σ' s ω).integrable_map_iff] at h4
  exact h4

theorem integrable_of_comp {φ : Hid2.Hid K X → ℂ}
    (h : ∀ σ σ' s ω, ENNReal.ofReal (wt K P X σ ω) ≠ 0 →
      Integrable (φ ∘ mkH K X σ σ' s ω) (nuD K P X σ σ' s)) :
    Integrable φ (Hid2.muPhi2 K P X) := by
  rw [muPhi2_eq']
  refine integrable_finsetSum_measure.2 fun σ _ => integrable_finsetSum_measure.2 fun σ' _ =>
    integrable_finsetSum_measure.2 fun s _ => integrable_finsetSum_measure.2 fun ω _ => ?_
  by_cases hc0 : ENNReal.ofReal (wt K P X σ ω) = 0
  · rw [hc0, zero_smul]; exact integrable_zero_measure
  · rw [integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
      (mkH_emb K X σ σ' s ω).integrable_map_iff]
    exact h σ σ' s ω hc0

theorem integral_decomp {φ : Hid2.Hid K X → ℂ} (hφ : Integrable φ (Hid2.muPhi2 K P X)) :
    ∫ η, φ η ∂(Hid2.muPhi2 K P X) = ∑ σ : Finset V, ∑ σ' : Finset V, ∑ s : X.St → Bool,
      ∑ ω : Hid2.Z12Om K X, (((ENNReal.ofReal (wt K P X σ ω)).toReal : ℝ) : ℂ) *
        ∫ c, φ (mkH K X σ σ' s ω c) ∂(nuD K P X σ σ' s) := by
  rw [muPhi2_eq'] at hφ ⊢
  have h1 := integrable_finsetSum_measure.1 hφ
  rw [integral_finsetSum_measure h1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h2 := integrable_finsetSum_measure.1 (h1 σ (mem_univ _))
  rw [integral_finsetSum_measure h2]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  have h3 := integrable_finsetSum_measure.1 (h2 σ' (mem_univ _))
  rw [integral_finsetSum_measure h3]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h4 := integrable_finsetSum_measure.1 (h3 s (mem_univ _))
  rw [integral_finsetSum_measure h4]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, (mkH_emb K X σ σ' s ω).integral_map, Complex.real_smul]

/-- The clipped weight factors through the spin weight when the trial weight is nonnegative. -/
theorem cw_eq (σ : Finset V) (ω : Hid2.Z12Om K X) (hz : 0 ≤ Hid2.z12Law K X ω) :
    (ENNReal.ofReal (wt K P X σ ω)).toReal =
      (ENNReal.ofReal (Hid2.spinLaw P σ)).toReal * Hid2.z12Law K X ω := by
  unfold wt
  rw [mul_comm, ENNReal.ofReal_mul hz, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz, mul_comm]

end Decomp

section Alg

variable (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d) (Gn : UnivGen d)
  (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (obs : Word d t × (Fin t → Fin m) → Finset ℕ)

/-- The (Z12) factor of a record at given trial outcomes. -/
noncomputable def zf (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X) (I : IRec2 d)
    (ω : Hid2.Z12Om K X) : ℂ :=
  Vals2.z12Fac K X (Vl.uZ p (Hid2.drop K X η)) (Vl.rdCode p I) (Vl.emCode p I) ω

/-- The placement coefficient at given trial outcomes. -/
noncomputable def cOm (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X) (ω : Hid2.Z12Om K X)
    (R D : Finset (IRec2 d)) : ℂ :=
  (∏ I ∈ R, zf K X Vl p η I ω) * ∏ J ∈ D, zf K X Vl p η J ω

theorem wFun_eq (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X)
    (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) (v : ℂ) :
    (In2 K P X Gn Vl obs).wFun K p I η a v =
      MvPolynomial.C (zf K X Vl p η I (Hid2.trials K X η)) * wFun0 K P X Gn Vl obs p I η a v := by
  unfold PhiIn2.wFun wFun0 zf
  rw [show (In2 K P X Gn Vl obs).val p I η v = Vals2.val K X Vl p I η v from rfl]
  unfold Vals2.val
  simp only [map_mul]
  ring

theorem phiPoly_eq (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X)
    (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) (v : ℂ) :
    (In2 K P X Gn Vl obs).phiPoly K tt p η a v =
      phiPolyW K P X Gn Vl obs (cOm K X Vl p η (Hid2.trials K X η)) tt p η a v := by
  classical
  unfold PhiIn2.phiPoly phiPolyW
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun D _ => ?_
  split_ifs with hv
  · simp_rw [wFun_eq K P X Gn Vl obs]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    unfold cOm
    rw [map_mul]
    ring
  · rfl

theorem phiPolyW_sum {ι : Type} (S : Finset ι) (w : ι → ℂ)
    (c : ι → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X) (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) (v : ℂ) :
    phiPolyW K P X Gn Vl obs (fun R D => ∑ i ∈ S, w i * c i R D) tt p η a v =
      ∑ i ∈ S, MvPolynomial.C (w i) * phiPolyW K P X Gn Vl obs (c i) tt p η a v := by
  classical
  unfold phiPolyW
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  split_ifs with hv
  · rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  · simp

/-- The integrand of Φ with the (Z12) coefficient at trial outcome `ω′`. -/
noncomputable def Hf (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (η : Hid2.Hid K X) (ω' : Hid2.Z12Om K X) : ℂ :=
  ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1), ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
    MvPolynomial.aeval (PhiIn.evalAt u z v)
      (phiPolyW K P X Gn Vl obs (cOm K X Vl p η ω') tt p η a v)

/-- **The integrand reads the trials only through the coefficient** (by definition). -/
theorem Hf_drop (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (σ σ' : Finset V) (s : X.St → Bool) (ω ω₁ ω' : Hid2.Z12Om K X) (c : Hid2.Cont V X.St) :
    Hf K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω c) ω' =
      Hf K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω₁ c) ω' := rfl

/-- Φ's integrand with the actual trial outcomes. -/
noncomputable def FhD (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (η : Hid2.Hid K X) : ℂ :=
  Hf K P X Gn Vl obs tt p u z v η (Hid2.trials K X η)

/-- Φ's integrand with the trials averaged. -/
noncomputable def GhD (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (η : Hid2.Hid K X) : ℂ :=
  ∑ ω', (Hid2.z12Law K X ω' : ℂ) * Hf K P X Gn Vl obs tt p u z v η ω'

theorem FhD_eq (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) :
    (fun η : Hid2.Hid K X => ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
      ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v) ((In2 K P X Gn Vl obs).phiPoly K tt p η a v)) =
      FhD K P X Gn Vl obs tt p u z v := by
  funext η
  unfold FhD Hf
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [phiPoly_eq K P X Gn Vl obs tt p η a v]

theorem GhD_eq (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) :
    (fun η : Hid2.Hid K X => ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
      ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          (phiPolyW K P X Gn Vl obs (z12Avg K X Vl p η) tt p η a v)) =
      GhD K P X Gn Vl obs tt p u z v := by
  funext η
  have hc : z12Avg K X Vl p η = fun R D =>
      ∑ ω' ∈ Finset.univ, (Hid2.z12Law K X ω' : ℂ) * cOm K X Vl p η ω' R D := by
    funext R D; rfl
  rw [hc]
  unfold GhD Hf
  simp only [phiPolyW_sum K P X Gn Vl obs, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem GhD_comp (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (σ σ' : Finset V) (s : X.St → Bool) (ω : Hid2.Z12Om K X) (c : Hid2.Cont V X.St) :
    GhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω c) =
      ∑ ω', (Hid2.z12Law K X ω' : ℂ) * FhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω' c) := by
  unfold GhD FhD
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Hf_drop K P X Gn Vl obs tt p u z v σ σ' s ω ω' ω' c]
  rfl

end Alg

/-- **Node D-10** (proved; frozen statement in `d6phi2Nodes`). -/
theorem phi2_z12_integrated (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (Gn : UnivGen d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (obs : Word d t × (Fin t → Fin m) → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : MeasureTheory.Integrable (fun η => ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
        ((In2 K P X Gn Vl obs).a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) ((In2 K P X Gn Vl obs).phiPoly K tt p η a v))
      (Hid2.muPhi2 K P X)) :
    (In2 K P X Gn Vl obs).phi K tt ext p u z v = phiZ K P X Gn Vl obs tt ext p u z v := by
  classical
  obtain ⟨hz0, hz1, -⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
  have hFint : Integrable (FhD K P X Gn Vl obs tt p u z v) (Hid2.muPhi2 K P X) :=
    (congrArg (fun f => Integrable f (Hid2.muPhi2 K P X)) (FhD_eq K P X Gn Vl obs tt p u z v)).mp hint
  have hcomp : ∀ σ σ' s, ENNReal.ofReal (Hid2.spinLaw P σ) ≠ 0 → ∀ ω',
      Integrable (fun c => (Hid2.z12Law K X ω' : ℂ) *
        FhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω' c)) (nuD K P X σ σ' s) := by
    intro σ σ' s hs ω'
    by_cases hzw : Hid2.z12Law K X ω' = 0
    · simp only [hzw, Complex.ofReal_zero, zero_mul]
      exact integrable_zero _ _ _
    · have hc0 : ENNReal.ofReal (wt K P X σ ω') ≠ 0 := by
        unfold wt
        rw [mul_comm, ENNReal.ofReal_mul (hz0' ω')]
        exact mul_ne_zero (by simpa using lt_of_le_of_ne (hz0' ω') (Ne.symm hzw)) hs
      exact (integrable_comp_of hFint σ σ' s ω' hc0).const_mul _
  have hGint : Integrable (GhD K P X Gn Vl obs tt p u z v) (Hid2.muPhi2 K P X) := by
    refine integrable_of_comp fun σ σ' s ω hc0 => ?_
    have hs : ENNReal.ofReal (Hid2.spinLaw P σ) ≠ 0 := by
      intro h0
      apply hc0
      unfold wt
      rw [mul_comm, ENNReal.ofReal_mul (hz0' ω), h0, mul_zero]
    have : (GhD K P X Gn Vl obs tt p u z v ∘ mkH K X σ σ' s ω) =
        fun c => ∑ ω', (Hid2.z12Law K X ω' : ℂ) *
          FhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω' c) :=
      funext fun c => GhD_comp K P X Gn Vl obs tt p u z v σ σ' s ω c
    rw [this]
    exact integrable_finsetSum _ fun ω' _ => hcomp σ σ' s hs ω'
  have hL : (In2 K P X Gn Vl obs).phi K tt ext p u z v =
      (ext : ℂ) * ∫ η, FhD K P X Gn Vl obs tt p u z v η ∂(Hid2.muPhi2 K P X) := by
    rw [← FhD_eq K P X Gn Vl obs tt p u z v]
    rfl
  have hR : phiZ K P X Gn Vl obs tt ext p u z v =
      (ext : ℂ) * ∫ η, GhD K P X Gn Vl obs tt p u z v η ∂(Hid2.muPhi2 K P X) := by
    rw [← GhD_eq K P X Gn Vl obs tt p u z v]
    rfl
  rw [hL, hR, integral_decomp hFint, integral_decomp hGint]
  refine congrArg (fun r => (ext : ℂ) * r) ?_
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hcw : ∀ ω, (((ENNReal.ofReal (wt K P X σ ω)).toReal : ℝ) : ℂ) =
      (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal * Hid2.z12Law K X ω : ℝ) : ℂ) :=
    fun ω => by rw [cw_eq σ ω (hz0' ω)]
  simp only [hcw]
  by_cases hs : ENNReal.ofReal (Hid2.spinLaw P σ) = 0
  · have h0 : (ENNReal.ofReal (Hid2.spinLaw P σ)).toReal = 0 := by rw [hs, ENNReal.toReal_zero]
    simp only [h0, zero_mul, Complex.ofReal_zero]
  · have hJ : ∀ ω, ∫ c, GhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω c) ∂(nuD K P X σ σ' s) =
        ∑ ω', (Hid2.z12Law K X ω' : ℂ) *
          ∫ c, FhD K P X Gn Vl obs tt p u z v (mkH K X σ σ' s ω' c) ∂(nuD K P X σ σ' s) := by
      intro ω
      simp only [GhD_comp K P X Gn Vl obs tt p u z v σ σ' s ω]
      rw [integral_finsetSum _ fun ω' _ => hcomp σ σ' s hs ω']
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [integral_const_mul]
    simp only [hJ]
    have hsum : ∀ (q : ℂ), ∑ ω : Hid2.Z12Om K X,
        (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal * Hid2.z12Law K X ω : ℝ) : ℂ) * q =
        (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal : ℝ) : ℂ) * q := by
      intro q
      simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, hz1', Complex.ofReal_one, one_mul]
    rw [hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    ring

end CritFPTAS.SC.Phi.N2
