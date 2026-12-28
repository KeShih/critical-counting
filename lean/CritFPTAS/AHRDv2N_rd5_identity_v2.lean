import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `rd5_identity_v2` (RD5v2)

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rd5_identity_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FIBRE `fibre_hyps` (taken verbatim as the explicit
hypothesis `H_fibre_hyps`).  Proof: the proved v1 node `AH.rd5_identity` (`ahm2bFinal`, root) on the fibre `𝓜.fibre η` at the empty mask; its conclusion at the point `()` is the v2 conclusion at `η` by unfolding (the fibre's class-D product is `Db2` at `η`).
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

open Classical in
theorem rd5_identity_v2
    (H_fibre_hyps : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (_hK : K.Ok) (ε ξ Ccap : ℝ)
      (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ)
      (_hH : RDHyps2 _hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (η₀ : 𝓜.base.ΦHid),
      RDHyps _hd (𝓜.fibre η₀) K ε ξ Ccap Dp rb bexp n s (-1) R)
    {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (hK : K.Ok) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s) :
    ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ),
      k ≤ H →
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.base.Hd, ((𝓜.base.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.base.Qb w ρ η h x * 𝓜.base.Sb ξ w ρ η h hits *
                𝓜.Db2 ξ w ρ η h hits) := by
  intro w hw ρ η α k β hk
  exact rd5_identity hd (𝓜.fibre η) K ε ξ Ccap Dp rb bexp n s (-1) R
    (H_fibre_hyps hd 𝓜 K hK ε ξ Ccap Dp rb bexp n s T R hH η) hξ hκ hc hcap w hw ρ () α k β hk

end CritFPTAS.AH.N2
