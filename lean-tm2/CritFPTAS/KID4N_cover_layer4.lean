import CritFPTAS.KID4Defs

/-!
# Node proof `cover_layer4` (`KID4N_cover_layer4`)

Port of the root `KIDN_cover_layer` to Φ v4 (`mkIn4Pi`, `pieceSet4`, `ValidR4Full`, `CoverOK4`, `arrFiber4`).
Proves `KID4Nodes.cover_layer4` verbatim (`cover.md:41–54`): evaluate the record weights at `(u,1,1)`,
factor the (A20) multiplicities, apply `A20ExactStmt`, and regroup the valid configurations by class
(`Finset.sum_fiberwise_of_maps_to`).  v2.1 (statement review P4): the fiber count is used only in
the weighted form `card · preVal = (∏ (m+n−1)^m) · preVal`.
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
  {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- Evaluation of one (Z12)-free record weight at `(u, 1, 1)`. -/
private lemma aeval_wFun03_kid4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (u : Fin 3 → ℂ) :
    MvPolynomial.aeval (PhiIn.evalAt u 1 1) (wFun03 K P X Gn Vl Pi p I η a 1) =
      (PhiIn.sgnC I.base.sgn * Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I (Hid2.drop K X.toV2 η) 1) *
        (u 0 ^ I.base.udeg.1 * u 1 ^ I.base.udeg.2.1 * u 2 ^ I.base.udeg.2.2) *
        (mkIn4Pi K P X Gn Vl Pi).toIn2.a20Fac K p I η a := by
  unfold wFun03 wFun0 PhiIn.monoU
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, PhiIn.evalAt]
  simp [Algebra.algebraMap_self, RingHom.id_apply]
  change _ = _ * PhiIn2.a20Fac K (In2 K P X.toV2 Gn (Vl.toVals2 P.G) fun q => obsOf K.g (Pi q.1))
    p I η a
  ring

private lemma prod_a20Fac_eq_kid4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (w : Word d t) (ρ : Fin t → Fin m) (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d))
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) :
    ∏ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.a20Fac K (w, ρ) I η a =
      ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ demSum K P X Gn Vl Pi w ρ η F τ *
        SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ othSum K P X Gn Vl Pi w ρ η F τ := by
  unfold PhiIn2.a20Fac demSum othSum
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rfl

end Helpers

/-- Cover layer: the full `O_*`-direct integrand at `(u,1,1)` is the covered class sum, pointwise in `η` (`cover.md:41–54`). -/
theorem cover_layer4_proof (hA20 : A20ExactStmt) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (w : Word d t) (ρ : Fin t → Fin m) (pn : KIDPin K X Tag)
    (hcov : CoverOK4 K P X Gn Vl Pi w ρ pn) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) :
    fullInt4 K P X Gn Vl Pi (w, ρ) u η = pn.coveredSum u η := by
  classical
  obtain ⟨hc1, hc2, -⟩ := hcov
  set valid : Finset (IRec2 d) → Prop := fun F => ValidR4Full K id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η) (Pi w) F
    with hvalid
  set S := ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t).powerset.filter valid with hS
  set g : ℕ → ℂ := fun p => pn.preVal u η p *
    ∏ τ, (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ) with hg
  -- one valid configuration contributes `g (preOf F)`
  have hterm : ∀ F ∈ S, (∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K, ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      ((zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F) *
        ∏ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.a20Fac K (w, ρ) I η a)) = g (pn.preOf η F) := by
    intro F hF
    obtain ⟨hFp, hFv⟩ := Finset.mem_filter.mp hF
    obtain ⟨hmem, hmult, hval⟩ := hc1 η F (Finset.mem_powerset.mp hFp) hFv
    obtain ⟨hbd, -⟩ := hc2 η _ hmem
    have hbd' : ∀ τ, demSum K P X Gn Vl Pi w ρ η F τ ≤ K.M20 ∧
        othSum K P X Gn Vl Pi w ρ η F τ ≤ K.M20 := fun τ => by
      rw [(hmult τ).1, (hmult τ).2]; exact hbd τ
    have hmom := hA20.1 K hK (demSum K P X Gn Vl Pi w ρ η F) (othSum K P X Gn Vl Pi w ρ η F) hbd'
    have hsplit : ∀ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K, ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
        ((zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F) *
          ∏ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.a20Fac K (w, ρ) I η a) =
        (zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F) *
          (((∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ) : ℝ) : ℂ) *
            ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ demSum K P X Gn Vl Pi w ρ η F τ *
              SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ othSum K P X Gn Vl Pi w ρ η F τ) := by
      intro a
      rw [prod_a20Fac_eq_kid4 K P X Gn Vl Pi w ρ η F a]
      unfold PhiIn2.a20Law
      ring
    have hmom' : ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ) : ℝ) : ℂ) *
          ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ demSum K P X Gn Vl Pi w ρ η F τ *
            SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ othSum K P X Gn Vl Pi w ρ η F τ =
        ∏ τ, (SCAn.A20.a20Mom (demSum K P X Gn Vl Pi w ρ η F τ)
          (othSum K P X Gn Vl Pi w ρ η F τ) : ℂ) := hmom
    rw [Finset.sum_congr rfl fun a _ => hsplit a, ← Finset.mul_sum, hmom', hval u, hg]
    simp only [(hmult _).1, (hmult _).2]
  -- expand the polynomial
  have hA : ∀ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K, MvPolynomial.aeval (PhiIn.evalAt u 1 1)
      (phiPolyFullW4 K P X Gn Vl Pi (fun F => zDirect3 K P X Vl (w, ρ) η F ∅) t (w, ρ) η a 1) =
      ∑ F ∈ S, (zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F) *
        ∏ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.a20Fac K (w, ρ) I η a := by
    intro a
    unfold phiPolyFullW4
    rw [map_sum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs with hv
    · rw [map_mul, MvPolynomial.aeval_C, map_prod]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.prod_congr rfl (fun I _ => aeval_wFun03_kid4 K P X Gn Vl Pi (w, ρ) I η a u)]
      unfold wProdNoA20
      rw [Finset.prod_mul_distrib]
      ring
    · simp
  unfold fullInt4
  rw [Finset.sum_congr rfl fun a _ => by rw [hA a, Finset.mul_sum], Finset.sum_comm,
    Finset.sum_congr rfl hterm]
  -- regroup by classes
  have hmaps : ∀ F ∈ S, pn.preOf η F ∈ pn.preTerms := by
    intro F hF
    obtain ⟨hFp, hFv⟩ := Finset.mem_filter.mp hF
    exact (hc1 η F (Finset.mem_powerset.mp hFp) hFv).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold KIDPin.coveredSum
  refine Finset.sum_congr rfl fun p hp => ?_
  have hfib : S.filter (fun F => pn.preOf η F = p) = arrFiber4 K P X Gn Vl Pi w ρ pn η p := by
    unfold arrFiber4
    rw [hS, Finset.filter_filter]
  rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const,
    hfib, nsmul_eq_mul]
  obtain ⟨-, hcard⟩ := hc2 η p hp
  split_ifs with hcv
  · rw [hg]
    have hone : ∀ τ, (if pn.preDem η p τ = 0 then (1 : ℂ)
        else (((pn.preDem η p τ + pn.preOth η p τ - 1 : ℕ) : ℂ) ^ pn.preDem η p τ)) *
        (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ) = 1 := by
      intro τ
      rw [hA20.2, if_neg (hcv τ)]
    calc ((arrFiber4 K P X Gn Vl Pi w ρ pn η p).card : ℂ) *
          (pn.preVal u η p * ∏ τ, (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ))
        = (((arrFiber4 K P X Gn Vl Pi w ρ pn η p).card : ℂ) * pn.preVal u η p) *
          ∏ τ, (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ) := by ring
      _ = ((∏ τ, (if pn.preDem η p τ = 0 then (1 : ℂ)
          else (((pn.preDem η p τ + pn.preOth η p τ - 1 : ℕ) : ℂ) ^ pn.preDem η p τ))) *
          pn.preVal u η p) *
          ∏ τ, (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ) := by
          rw [hcard hcv u]
      _ = pn.preVal u η p * ∏ τ, ((if pn.preDem η p τ = 0 then (1 : ℂ)
          else (((pn.preDem η p τ + pn.preOth η p τ - 1 : ℕ) : ℂ) ^ pn.preDem η p τ)) *
          (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = pn.preVal u η p := by rw [Finset.prod_congr rfl fun τ _ => hone τ, Finset.prod_const_one,
          mul_one]
  · unfold KIDPin.Covered at hcv
    simp only [not_forall, not_not] at hcv
    obtain ⟨τ, h1, h0⟩ := hcv
    have hz : ∏ τ, (SCAn.A20.a20Mom (pn.preDem η p τ) (pn.preOth η p τ) : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [SCAn.A20.a20Mom, h1, h0])
    rw [hg]; simp only [hz, mul_zero]

end CritFPTAS.SC.KID
