import CritFPTAS.KIDDefs

/-!
# Node proof `stretch_b22_layer` (`KIDN_stretch_b22_layer`)

Proves `KIDNodes.stretch_b22_layer` verbatim (`placement.md:52–60`, `cover.md` §1).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Route 3→4: (B22) alternatives and stretch concatenation into `IRec2` (`placement.md:59`, `cover.md:41`). -/
theorem stretch_b22_layer_proof (hB22 : B22ExpandStmt) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (L : LayerData K P w X) (Pi : Word d t → Finset ℕ) (hstr : L.StretchConcatIface Pi)
    (u : Fin 3 → ℂ) :
    L.layer3 u = L.layer4 u := by
  obtain ⟨h3p, h4p⟩ := hstr
  unfold LayerData.layer3 LayerData.layer4
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  rw [h3p u η, ← h4p u η]
  unfold LayerData.preB22Integrand
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  exact hB22 (L.sPos γ r) (L.sNmax γ r) (L.marks3 γ ∪ wallMk (Pi w))
    (L.sKf u η γ r) (L.sKinf u η γ r)

end CritFPTAS.SC.KID
