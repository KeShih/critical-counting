import CritFPTAS.RD4LDefs
import CritFPTAS.RD12LN_hom_sum

/-!
# RD12 (R18): the record-level homogeneity bridge for the concrete RD4 model (`RD12LBridgeRD4`)

Obligation `rd12`; design log `reports/RD12-design.md`, "Statement review and changes" (review
MEDIUM 1, optional bridge).  Sorry-free.  It imports the frozen RD4 definitions `RD4LDefs`
(sha256 `74fc230c…`, `frozen/rd4/`) and the RD12 node proof `RD12LN_hom_sum`, never a skeleton.

* `RecHom` — the record-level clause: every implicit record of a name has `u`-degree the name's
  degree and no auxiliary power (`readout.md:7, 33`; owner RD4 / D6-UNIV).
* `homRep_model4` — `RecHom` gives `HomRep` for the concrete static coefficient `coef4`
  (`RD4LDefs.lean:148`, the `β = 0` record monomials `impMono`).
* `r18hom_model4` — hence the field shape `R18HomShape` of `RDHyps2.r18hom` for `model4`.

Remaining hypothesis (named, P16 rule 6): `RecHom` (D6-UNIV generator / RD4 PD-INST).
-/

noncomputable section

namespace CritFPTAS.RD12L.BridgeRD4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.RD4L

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

open Classical in
/-- **RecHom**: the records of a name have its `u`-degree and auxiliary power `0` (`readout.md:7, 33`; `RD4LDefs.lean:148`). -/
def RecHom : Prop :=
  ∀ n : NmT K P X Gn Vl,
    ∀ I ∈ ((In4 K P X Gn Vl).toIn2.nameRecR K t).filter (fun I => I.key K = n.1),
      I.base.udeg.1 + I.base.udeg.2.1 + I.base.udeg.2.2 = n.1.shape.1 ∧ I.base.aux = 0

/-- **`RecHom` gives `HomRep` for `model4`**: `coef4` is a sum of `β = 0` D7 static monomials (`readout.md:7, 33`; `RD4LDefs.lean:148`). -/
theorem homRep_model4 [IsProbabilityMeasure (muH4 K P X Gn Vl)] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl)))
    (h : RecHom P t K X Gn Vl) :
    HomRep (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base := by
  classical
  intro w ρ η n
  refine ⟨IRec2 d, ((In4 K P X Gn Vl).toIn2.nameRecR K t).filter (fun I => I.key K = n.1),
    fun I => PhiIn.sgnC I.base.sgn * (Ci.at w ρ (Hid2.drop K X.toV2 η.1) I n.1 *
      z12Rec K P X Vl (w, ρ) I η.1) * (In4 K P X Gn Vl).toIn2.a20Fac K (w, ρ) I η.1 η.2,
    fun I => I.base.udeg, fun I => I.base.cost K.toV1, fun _ => 0, fun I => I.base.aux, ?_, ?_⟩
  · show coef4 K P X Gn Vl Ci w ρ η n = _
    unfold coef4
    refine sum_congr ?_ fun I _ => ?_
    · rfl
    · simp only [impMono, RD12L.d7Mono]
      ring
  · intro I hI
    obtain ⟨h1, h2⟩ := h n I hI
    exact ⟨h1, rfl, h2⟩

/-- **The field `r18hom` for `model4`** from the record-level clause (`readout.md:7, 33`; `AHRDv2Model.lean:222`). -/
theorem r18hom_model4 [IsProbabilityMeasure (muH4 K P X Gn Vl)] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl)))
    (h : RecHom P t K X Gn Vl) :
    RD12L.R18HomShape (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base := by
  intro w ρ η n μ hμ
  obtain ⟨ι, s, cf, δ, cost, β, aux, hc, hk⟩ :=
    homRep_model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7 h w ρ η n
  rw [hc] at hμ
  exact RD12L.N.hom_sum_proof s cf δ cost β aux _ hk μ hμ

end Model

end CritFPTAS.RD12L.BridgeRD4
