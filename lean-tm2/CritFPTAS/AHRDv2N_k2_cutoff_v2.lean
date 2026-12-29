import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `k2_cutoff_v2` (K2v2)

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.k2_cutoff_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FOLD `fold_hyps` (taken verbatim as the explicit
hypothesis `H_fold_hyps`).  Proof: the proved v1 node `AH.k2_cutoff` (`ahm2bFinal`, root) at `foldK d K` (which keeps `ρu, ν, rv, CB`), applied to the fold, which has the same Φ (`Φv`, hence `phiLet`) as `base`.
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

theorem k2_cutoff_v2
    (H_fold_hyps : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps2 _hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R),
      ∃ ε₁ : ℝ, RDHyps _hd 𝓜.fold (foldK d K) ε₁ ξ Ccap Dp rb bexp n s T R)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (CT Cd D : ℝ) (hCT : 0 ≤ CT)
    (hCd : 0 ≤ Cd) :
    ∃ (Cz Cv : ℝ) (lam : ℕ → ℕ → ℝ), 0 ≤ Cz ∧ 0 ≤ Cv ∧ (∀ N j, 0 ≤ lam N j ∧ lam N j ≤ 1) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < s → s < 1 / 2 → 0 ≤ T → T ≤ CT * scaleL n s →
      RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
        (P.toTree hd).levelNormSq (fun tt w => coefFn P Qd R Dp rb bexp n T α tt w -
          levFn t (fun w => ∑ k ∈ range (cutL Cz n s + 1), ∑ β ∈ range (cutL Cv n s + 1),
            lam (cutL Cv n s) β * (𝓜.base.phiLet w α k β).re) tt w) t ≤
          Real.exp (-D * scaleL n s) ^ 2 := by
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ :=
    k2_cutoff hd (foldK d K) (foldK_ok hK) CT Cd D hCT hCd
  refine ⟨Cz, Cv, lam, hCz, hCv, hlam, ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ κ c B 𝓜 ε ξ Ccap hs0 hs1 hT0 hT1 hH α hα
  obtain ⟨ε₁, hH₁⟩ := H_fold_hyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH
  exact hcut P Qd Dp rb bexp n t s T R 𝓜.fold ε₁ ξ Ccap hs0 hs1 hT0 hT1 hH₁ α hα

end CritFPTAS.AH.N2
