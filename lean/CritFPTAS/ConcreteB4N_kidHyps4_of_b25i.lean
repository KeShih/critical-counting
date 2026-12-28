import CritFPTAS.ConcreteB4Defs

/-!
# ConcreteB v4, node HYPS4 (`kidHyps4_of_b25i`): proof

Frozen statement `ConcreteB4Nodes.lean` (`N.kidHyps4_of_b25i`).  The `⇐` half of the root
`SC.KID.kid4Hyps_iff` (`KID4Final.lean:295`) with `SC.Cover.N.proj_vanish_proof` and `bare_path_simple`.
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

theorem kidHyps4_of_b25i_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hT : SC.KID.TechOK4 K P X Gn Vl Pi w ρ)
    (hC : ∃ pn : SC.KID.KIDPin K X Tag, SC.KID.CoverOK4 K P X Gn Vl Pi w ρ pn)
    (hE : ∀ u : Fin 3 → ℂ, (mkIn4Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
      evalC3 (u 0) (u 1) (u 2) (Cpoly P Qd R t w ρ)) :
    SC.KID.KIDHyps4 K P X Gn Vl Pi w ρ Qd R :=
  (SC.KID.kid4Hyps_iff hd Qd R K hK SC.Cover.N.proj_vanish_proof P w
    ((SC.KID.bare_path_simple P w).1 hw) ρ X hℓ Gn Vl Pi).2 ⟨hT, hC, hE⟩

end CritFPTAS.ConcreteB4.N
