import CritFPTAS.KID4Defs

/-!
# Node proof `phi4_z12_integrated` (`KID4N_phi4_z12_integrated`)

Proves `KID4Nodes.phi4_z12_integrated` verbatim (`shortening.md:159`).  Port of the root
`KIDN_phi3_z12_integrated` with Φ v4 (`mkIn4Pi`, `phiPolyW4`, `phiZ4`): the placement indicator
`PValidR4` does not read the (Z12) trials, exactly as `PValidR3` did.
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

section Alg

variable (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)

private lemma wFun_eq4 (p : Word d t × (Fin t → Fin m)) (I : IRec2 d)
    (η : Hid2.Hid K X.toV2) (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    (mkIn4Pi K P X Gn Vl Pi).toIn2.wFun K p I η a v =
      MvPolynomial.C (N2.zf K X.toV2 (Vl.toVals2 P.G) p η I (Hid2.trials K X.toV2 η)) *
        wFun03 K P X Gn Vl Pi p I η a v :=
  N2.wFun_eq K P X.toV2 Gn (Vl.toVals2 P.G) (fun q => obsOf K.g (Pi q.1)) p I η a v

private lemma phiPoly_eq4 (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X.toV2) (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    (mkIn4Pi K P X Gn Vl Pi).phiPoly K tt p η a v =
      phiPolyW4 K P X Gn Vl Pi
        (N2.cOm K X.toV2 (Vl.toVals2 P.G) p η (Hid2.trials K X.toV2 η)) tt p η a v := by
  classical
  unfold PhiIn4.phiPoly phiPolyW4
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun D _ => ?_
  rw [show (mkIn4Pi K P X Gn Vl Pi).perm p = Pi p.1 from rfl]
  split_ifs with hv
  · simp_rw [wFun_eq4 K P X Gn Vl Pi]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    unfold N2.cOm
    rw [map_mul]
    ring
  · rfl

private lemma phiPolyW4_sum {ι : Type} (S : Finset ι) (w : ι → ℂ)
    (c : ι → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    phiPolyW4 K P X Gn Vl Pi (fun R D => ∑ i ∈ S, w i * c i R D) tt p η a v =
      ∑ i ∈ S, MvPolynomial.C (w i) * phiPolyW4 K P X Gn Vl Pi (c i) tt p η a v := by
  classical
  unfold phiPolyW4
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

/-- The Φv4 integrand with its (Z12) coefficient evaluated at `ω'` (`d6phi2N_phi2_z12_integrated.lean:173`). -/
private noncomputable def Hf4 (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ)
    (z v : ℂ) (η : Hid2.Hid K X.toV2) (ω' : Hid2.Z12Om K X.toV2) : ℂ :=
  ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u z v)
        (phiPolyW4 K P X Gn Vl Pi (N2.cOm K X.toV2 (Vl.toVals2 P.G) p η ω') tt p η a v)

private lemma Hf4_drop (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (σ σ' : Finset V) (s : X.toV2.St → Bool) (ω ω₁ ω' : Hid2.Z12Om K X.toV2)
    (c : Hid2.Cont V X.toV2.St) :
    Hf4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω c) ω' =
      Hf4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω₁ c) ω' := rfl

/-- Φv4's integrand with the actual trial outcomes (`d6phi2N_phi2_z12_integrated.lean:186`). -/
private noncomputable def FhD4 (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ)
    (z v : ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  Hf4 K P X Gn Vl Pi tt p u z v η (Hid2.trials K X.toV2 η)

/-- Φv4's integrand with the trial outcomes averaged (`d6phi2N_phi2_z12_integrated.lean:191`). -/
private noncomputable def GhD4 (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ)
    (z v : ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ ω', (Hid2.z12Law K X.toV2 ω' : ℂ) * Hf4 K P X Gn Vl Pi tt p u z v η ω'

private lemma FhD4_eq (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) :
    (fun η : Hid2.Hid K X.toV2 => ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          ((mkIn4Pi K P X Gn Vl Pi).phiPoly K tt p η a v)) =
      FhD4 K P X Gn Vl Pi tt p u z v := by
  funext η
  unfold FhD4 Hf4
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [phiPoly_eq4 K P X Gn Vl Pi tt p η a v]

private lemma GhD4_eq (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) :
    (fun η : Hid2.Hid K X.toV2 => ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          (phiPolyW4 K P X Gn Vl Pi (z12Avg3 K P X Vl p η) tt p η a v)) =
      GhD4 K P X Gn Vl Pi tt p u z v := by
  funext η
  have hc : z12Avg3 K P X Vl p η = fun R D =>
      ∑ ω' ∈ Finset.univ, (Hid2.z12Law K X.toV2 ω' : ℂ) *
        N2.cOm K X.toV2 (Vl.toVals2 P.G) p η ω' R D := by
    funext R D
    rfl
  rw [hc]
  unfold GhD4 Hf4
  simp only [phiPolyW4_sum K P X Gn Vl Pi, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma GhD4_comp (tt : ℕ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (σ σ' : Finset V) (s : X.toV2.St → Bool) (ω : Hid2.Z12Om K X.toV2)
    (c : Hid2.Cont V X.toV2.St) :
    GhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω c) =
      ∑ ω', (Hid2.z12Law K X.toV2 ω' : ℂ) *
        FhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω' c) := by
  unfold GhD4 FhD4
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Hf4_drop K P X Gn Vl Pi tt p u z v σ σ' s ω ω' ω' c]
  rfl

end Alg

/-- Integrating the (Z12) trials first in Φ v4 gives `phiZ4` (`shortening.md:159`, `d6phi2Final.lean:62`). -/
theorem phi4_z12_integrated_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ)
    (hint : Integrable (fun η =>
      ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi K P X Gn Vl Pi).phiPoly K tt p η a v)) (X.muPhi3 K P)) :
    (mkIn4Pi K P X Gn Vl Pi).phi K tt ext p u z v = phiZ4 K P X Gn Vl Pi tt ext p u z v := by
  classical
  obtain ⟨hz0, hz1, -⟩ := SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1
    (Hid2.JA X.toV2) (Hid2.ℓA X.toV2) hℓ
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X.toV2 ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X.toV2 ω = 1 := hz1
  have hFint : Integrable (FhD4 K P X Gn Vl Pi tt p u z v) (Hid2.muPhi2 K P X.toV2) :=
    (congrArg (fun f => Integrable f (Hid2.muPhi2 K P X.toV2))
      (FhD4_eq K P X Gn Vl Pi tt p u z v)).mp hint
  have hcomp : ∀ σ σ' s, ENNReal.ofReal (Hid2.spinLaw P σ) ≠ 0 → ∀ ω',
      Integrable (fun c => (Hid2.z12Law K X.toV2 ω' : ℂ) *
        FhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω' c))
        (N2.nuD K P X.toV2 σ σ' s) := by
    intro σ σ' s hs ω'
    by_cases hzw : Hid2.z12Law K X.toV2 ω' = 0
    · simp only [hzw, Complex.ofReal_zero, zero_mul]
      exact integrable_zero _ _ _
    · have hc0 : ENNReal.ofReal (N2.wt K P X.toV2 σ ω') ≠ 0 := by
        unfold N2.wt
        rw [mul_comm, ENNReal.ofReal_mul (hz0' ω')]
        exact mul_ne_zero (by simpa using lt_of_le_of_ne (hz0' ω') (Ne.symm hzw)) hs
      exact (N2.integrable_comp_of hFint σ σ' s ω' hc0).const_mul _
  have hGint : Integrable (GhD4 K P X Gn Vl Pi tt p u z v) (Hid2.muPhi2 K P X.toV2) := by
    refine N2.integrable_of_comp fun σ σ' s ω hc0 => ?_
    have hs : ENNReal.ofReal (Hid2.spinLaw P σ) ≠ 0 := by
      intro h0
      apply hc0
      unfold N2.wt
      rw [mul_comm, ENNReal.ofReal_mul (hz0' ω), h0, mul_zero]
    have heq : (GhD4 K P X Gn Vl Pi tt p u z v ∘ N2.mkH K X.toV2 σ σ' s ω) =
        fun c => ∑ ω', (Hid2.z12Law K X.toV2 ω' : ℂ) *
          FhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω' c) :=
      funext fun c => GhD4_comp K P X Gn Vl Pi tt p u z v σ σ' s ω c
    rw [heq]
    exact integrable_finsetSum _ fun ω' _ => hcomp σ σ' s hs ω'
  have hL : (mkIn4Pi K P X Gn Vl Pi).phi K tt ext p u z v =
      (ext : ℂ) * ∫ η, FhD4 K P X Gn Vl Pi tt p u z v η ∂(Hid2.muPhi2 K P X.toV2) := by
    rw [← FhD4_eq K P X Gn Vl Pi tt p u z v]
    rfl
  have hR : phiZ4 K P X Gn Vl Pi tt ext p u z v =
      (ext : ℂ) * ∫ η, GhD4 K P X Gn Vl Pi tt p u z v η ∂(Hid2.muPhi2 K P X.toV2) := by
    rw [← GhD4_eq K P X Gn Vl Pi tt p u z v]
    rfl
  rw [hL, hR, N2.integral_decomp hFint, N2.integral_decomp hGint]
  refine congrArg (fun r => (ext : ℂ) * r) ?_
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hcw : ∀ ω, (((ENNReal.ofReal (N2.wt K P X.toV2 σ ω)).toReal : ℝ) : ℂ) =
      (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal * Hid2.z12Law K X.toV2 ω : ℝ) : ℂ) :=
    fun ω => by rw [N2.cw_eq σ ω (hz0' ω)]
  simp only [hcw]
  by_cases hs : ENNReal.ofReal (Hid2.spinLaw P σ) = 0
  · have h0 : (ENNReal.ofReal (Hid2.spinLaw P σ)).toReal = 0 := by rw [hs, ENNReal.toReal_zero]
    simp only [h0, zero_mul, Complex.ofReal_zero]
  · have hJ : ∀ ω, ∫ c, GhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω c)
        ∂(N2.nuD K P X.toV2 σ σ' s) =
        ∑ ω', (Hid2.z12Law K X.toV2 ω' : ℂ) *
          ∫ c, FhD4 K P X Gn Vl Pi tt p u z v (N2.mkH K X.toV2 σ σ' s ω' c)
            ∂(N2.nuD K P X.toV2 σ σ' s) := by
      intro ω
      simp only [GhD4_comp K P X Gn Vl Pi tt p u z v σ σ' s ω]
      rw [integral_finsetSum _ fun ω' _ => hcomp σ σ' s hs ω']
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [integral_const_mul]
    simp only [hJ]
    have hsum : ∀ (q : ℂ), ∑ ω : Hid2.Z12Om K X.toV2,
        (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal * Hid2.z12Law K X.toV2 ω : ℝ) : ℂ) * q =
        (((ENNReal.ofReal (Hid2.spinLaw P σ)).toReal : ℝ) : ℂ) * q := by
      intro q
      simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, hz1', Complex.ofReal_one, one_mul]
    rw [hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    ring

end CritFPTAS.SC.KID
