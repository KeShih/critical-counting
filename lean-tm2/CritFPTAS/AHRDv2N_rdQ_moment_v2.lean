import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `rdQ_moment_v2` (RQv2)

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rdQ_moment_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FOLD `fold_hyps` (taken verbatim as the explicit
hypothesis `H_fold_hyps`).  Proof: the proved v1 node `AH.rdQ_moment` (`ahm2bFinal`, root) at the fixed constants `foldK d K` (`foldK_ok`), applied to the fold `𝓜.fold` with its instance-dependent loss; the fold has the same table law, hits and hidden law as `base`.
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

theorem rdQ_moment_v2
    (H_fold_hyps : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps2 _hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R),
      ∃ ε₁ : ℝ, RDHyps _hd 𝓜.fold (foldK d K) ε₁ ξ Ccap Dp rb bexp n s T R)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ CQm : ℝ, 0 ≤ CQm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < ξ → ξ < 1 → (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      0 < s → s < 1 / 2 → 0 ≤ T →
      RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      Integrable (fun η => 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
        Real.exp (c₁ * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ)))) 𝓜.base.μΦ ∧
      ∫ η, 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.base.μΦ ≤
        Real.exp (CQm * (scaleL n s + T)) := by
  obtain ⟨B₁, hB₁⟩ := rdQ_moment hd (foldK d K) (foldK_ok hK) c₁ hc₁
  refine ⟨B₁, fun B hB => ?_⟩
  obtain ⟨CQm, hCQm, hQ⟩ := hB₁ B hB
  refine ⟨CQm, hCQm, ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ κ c 𝓜 ε ξ Ccap hξ0 hξ1 hκ hc hs0 hs1 hT hH
  obtain ⟨ε₁, hH₁⟩ := H_fold_hyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH
  exact hQ P Qd Dp rb bexp n t s T R 𝓜.fold ε₁ ξ Ccap hξ0 hξ1 hκ hc hs0 hs1 hT hH₁

end CritFPTAS.AH.N2
