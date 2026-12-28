import CritFPTAS.ConcreteB4Defs

/-!
# ConcreteB v4, node ROUTE4 (`b25i_of_route`): proof

Frozen statement `ConcreteB4Nodes.lean` (`N.b25i_of_route`).  Root `SC.KID.kid4_normal_form` (Φ v4 at
`ext = 1` is `E[unmatched + covered]`) and the v3 route `SC.KID.kid_route` (`𝒞 = E[unmatched + covered]`
from `RouteOK`, with the root `kid_k10_cont`, `b22_alt_expand`).
-/

noncomputable section

set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

theorem b25i_of_route_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (Qd : Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (ht : 1 ≤ t) (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hT : SC.KID.TechOK4 K P X Gn Vl Pi w ρ) (pn : SC.KID.KIDPin K X Tag)
    (hC : SC.KID.CoverOK4 K P X Gn Vl Pi w ρ pn) (hU : SC.KID.UnmOK K P X pn)
    (L : SC.KID.LayerData K P w X) (hL : L.RouteOK Qd R ρ Gn Pi pn) (u : Fin 3 → ℂ) :
    (mkIn4Pi K P X Gn Vl Pi).phi K t 1 (w, ρ) u 1 1 =
      evalC3 (u 0) (u 1) (u 2) (Cpoly P Qd R t w ρ) := by
  have hbare := (SC.KID.bare_path_simple P w).1 hw
  rw [SC.KID.kid4_normal_form d hd m K hK SC.Cover.N.proj_vanish_proof V P t w ρ hbare Tag X Gn Vl Pi
    hℓ hT pn hC hU 1 u, Complex.ofReal_one, one_mul,
    SC.KID.kid_route K hK SC.KID.kid_k10_cont SC.KID.b22_alt_expand P Qd R ht w hbare ρ X Gn Pi pn L
      hL u]

end CritFPTAS.ConcreteB4.N
