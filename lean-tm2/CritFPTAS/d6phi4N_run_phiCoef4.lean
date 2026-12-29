import CritFPTAS.CoefficientRules
import CritFPTAS.d6phi4Defs

/-!
# Node proof `run_phiCoef4` (d6phi4; frozen statement in `d6phi4Nodes`)

Proves the frozen node verbatim as `CritFPTAS.SC.Phi.N4.run_phiCoef4`; imports the sorry-free
`d6phi4Defs` only.

Proof.  With the run generator the v4 piece set is `{W}` (`univ4_GnRun`, `W` satisfies `SuppOK4`), the
name set is empty, and both `(∅, ∅)` and `({W}, ∅)` are v4-valid (`valsOne` passes every filter;
`pvalidR4_wallRun` with `0 ∈ Π ⊆ [0, t]`), so the placement sum is `1 + w(W)`.  The value of `W` under
`valsOne` is `1` (word factor `1`, no rows, no runs; no (Z12) read or label since `W` has no rows), its
(A20) factor is `1` (no multiplicity), its sign is `+`, its `u`-degree is `δ`, its cost is `|δ| + 1`
and its auxiliary degree `0`; so after `e := 1` its weight is the monomial `u^δ z^{|δ|+1}` and the
`[u^δ z^{|δ|+1}]` coefficient of the placement sum is `1` (the constant `1` does not contribute, the
exponent being nonzero).  Integrating against the (A20)-fin law (mass one, `a20Law_prob`) and the
hidden law (a probability measure, `muPhi2_isProb`) gives `ext`.

Reused: `univ4_GnRun`, `wf4_wallRun`, `wallRun_implicit`, `pvalidR4_empty`, `pvalidR4_wallRun`,
`cost_wallRun` (`d6phi4Defs`); root `a20Law_prob`, `muPhi2_isProb`; Mathlib `MvPolynomial.X_pow_eq_monomial`,
`monomial_mul`, `coeff_monomial`, `coeff_one`, `MeasureTheory.integral_const`.
-/

namespace CritFPTAS.SC.Phi.N4

open Finset MeasureTheory

/-- **Node RUN-COEF** (frozen statement, verbatim; **proved**). -/
theorem run_phiCoef4 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd2 : 2 ≤ d) (hd : 0 < d)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a)
    (δ : ℕ × ℕ × ℕ) (Pi : Word d t → Finset ℕ) (hPi : ∀ w, 0 ∈ Pi w ∧ Pi w ⊆ range (t + 1))
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (v : ℂ) :
    (mkIn4Pi K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V) Pi).phiCoef K t ext p δ
      (δ.1 + δ.2.1 + δ.2.2 + 1) v = (ext : ℂ) := by
  classical
  have hg : 1 ≤ K.g := by have := hK.1.1; dsimp only [PhiConst2.toV1] at this; omega
  set In := mkIn4Pi K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V) Pi with hIn
  set W : IRec2 d := wallRun hd t δ with hW
  set k := δ.1 + δ.2.1 + δ.2.2 + 1 with hk
  have hS : SuppOK4 K t W := (wf4_wallRun hg).2.2.2.2.2.2.2.1
  have hP : In.pieceSet4 K t = {W} := by
    unfold PhiIn4.pieceSet4
    show (univ4 K (GnRun hd t δ) t).filter _ = _
    rw [univ4_GnRun hg]
    ext I
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, hS⟩
  have hN : In.nameSet4 K t = ∅ := by
    unfold PhiIn4.nameSet4
    rw [hP]
    ext I
    simp only [mem_filter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro h
    subst h
    rw [hW, wallRun_implicit]
    simp
  have hne : (∅ : Finset (IRec2 d)) ≠ {W} := (Finset.singleton_ne_empty _).symm
  have hps : ({W} : Finset (IRec2 d)).powerset = {∅, {W}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  -- the value of the run wall under the trivial bundle is `1`
  have hval : ∀ η : In.toIn2.Hid, In.toIn2.val p W η v = 1 := by
    intro η
    show Vals2.val K X.toV2 ((valsOne m t (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G) p W η v = 1
    simp [Vals2.val, Vals2.val0, Vals3.Vals.toVals2, valsOne, Vals3.runPart, Vals2.Vals.rdCode,
      Vals2.Vals.emCode, IRec2.reads, IRec2.emits, hW, wallRun, Vals2.z12Fac, SC.Z12.phaseProd,
      SC.Z12.emitProd, SC.Z12.readProd, Vals2.readsA]
    rfl
  -- its (A20) factor is `1`
  have ha20 : ∀ (η : In.toIn2.Hid) (a : In.toIn2.A20H K), In.toIn2.a20Fac K p W η a = 1 := by
    intro η a
    unfold PhiIn2.a20Fac
    refine Finset.prod_eq_one fun τ _ => ?_
    show _ ^ ((valsOne m t (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G).dem p (Hid2.drop K X.toV2 η) W τ *
      _ ^ ((valsOne m t (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G).oth p (Hid2.drop K X.toV2 η) W τ = 1
    simp [Vals3.Vals.toVals2, valsOne]
  -- after `e := 1` its weight is the monomial `u^δ z^k`
  have hwt : ∀ (η : In.toIn2.Hid) (a : In.toIn2.A20H K),
      PhiIn.setE1 (In.toIn2.wFun K p W η a v) = MvPolynomial.monomial (PhiIn.expUZ δ k) 1 := by
    intro η a
    have hc : (wallRun hd t δ).base.cost K.toV1 = k := cost_wallRun
    unfold PhiIn2.wFun
    rw [hval η, ha20 η a]
    simp only [hW, wallRun_udeg] at hc ⊢
    rw [hc]
    have hsg : PhiIn.sgnC (wallRun hd t δ).base.sgn = 1 := rfl
    have hax : (wallRun hd t δ).base.aux = 0 := rfl
    rw [hsg, hax]
    simp only [mul_one, map_one, one_mul, pow_zero, PhiIn.monoU, PhiIn.setE1, map_mul, map_pow,
      MvPolynomial.aeval_X]
    simp only [show ((0 : Fin 6) = 5) = False by decide, show ((1 : Fin 6) = 5) = False by decide,
      show ((2 : Fin 6) = 5) = False by decide, show ((3 : Fin 6) = 5) = False by decide, if_false]
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, PhiIn.expUZ]
  -- the coefficient is `1` at every hidden datum and (A20) atom
  have hexp : PhiIn.expUZ δ k ≠ 0 := by
    intro h
    have h3 := congrArg (fun f : Fin 6 →₀ ℕ => f 3) h
    simp [PhiIn.expUZ, hk] at h3
  have hcoef : ∀ (η : In.toIn2.Hid) (a : In.toIn2.A20H K),
      AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ δ k) = 1 := by
    intro η a
    have hf : In.toIn2.filt p η W W := by
      show ((valsOne m t (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G).filt p (Hid2.drop K X.toV2 η) W W
      simp [Vals3.Vals.toVals2, valsOne]
    have hv0 : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) (∅ : Finset (IRec2 d))
        (∅ : Finset (IRec2 d)) := pvalidR4_empty _ _
    have hv1 : PValidR4 K id id (In.toIn2.filt p η) (In.perm p) {W} (∅ : Finset (IRec2 d)) :=
      pvalidR4_wallRun (hPi p.1).1 (hPi p.1).2 _ hf
    have hpoly : In.phiPoly K t p η a v = 1 + In.toIn2.wFun K p W η a v := by
      unfold PhiIn4.phiPoly
      rw [hP, hN, hps, Finset.powerset_empty, Finset.sum_pair hne, Finset.sum_singleton,
        Finset.sum_singleton, if_pos hv0, if_pos hv1]
      simp
    rw [hpoly, map_add, map_one, MvPolynomial.coeff_add, CritFPTAS.CoefficientRules.coeff_one, if_neg hexp.symm,
      hwt η a, CritFPTAS.CoefficientRules.coeff_monomial, if_pos rfl, zero_add]
  -- integrate
  have hsum : ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) = 1 := by
    obtain ⟨-, h1⟩ := a20Law_prob K hK In.toIn2
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  have : IsProbabilityMeasure In.toIn2.μH := muPhi2_isProb K hK P hd2 X.toV2 hℓ
  unfold PhiIn4.phiCoef
  simp_rw [hcoef, mul_one, hsum]
  simp

end CritFPTAS.SC.Phi.N4
