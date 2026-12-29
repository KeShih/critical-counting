import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.KID4Final
import CritFPTAS.KIDFinal
import CritFPTAS.SCCoverN_proj_vanish

/-!
# ConcreteB v4 (K-ID-EXPAND on D6 v4): definitions and named per-instance Props (`ConcreteB4Defs`, sorry-free)

Line ConcreteB, version 4 (key `concreteb4`); design report `reports/CONCRETEB4-design.md`.  This re-points
ConcreteB to the frozen READOUT-ASM v4 owner Prop `ReadoutAsm4.ConcreteB4 F tS` (`ReadoutAsm4Defs.lean:352`),
which is K-ID v4's `KIDHyps4` (`KID4Defs.lean:244`) at every live path with `1 ≤ t` of every admissible
instance of the family `F : Fam4 d Qd`, at `Π = SCB25.piBare`.  Nothing here is new mathematics: the
content of `ConcreteB4` is the source's identity `(B25)(i)` (`combination.md:21`) at the concrete family,
which is named below and stays OPEN.

## The reduction (root `SC.KID.kid4Hyps_iff`, `KID4Final.lean:295`)
`KIDHyps4 ⇔ TechOK4 ∧ (∃ CoverOK4 pin) ∧ (Φ v4(u,1,1) at ext = 1 = 𝒞(u))`.  `TechOK4` is three clauses:
the (Z12) coding (= `ConcreteA4` clause [A15]), integrability at `(u,1,1)` (= [A16] at `z = v = 1`), and
`SplitUnivOK` on `pieceSet4` (named below, owner ConcreteA).  So `ConcreteB4` follows from `ConcreteA4`
and three named per-instance Props, each listed here (LOCAL_WORKFLOW §2.6):

* `SplitAt4 F tS` — `SplitUnivOK` on Φ v4's recorded universe (`KIDDefs.lean:153`; `placement.md:49`).
  Owner ConcreteA (CA-1 normal form; v3 analogue proved as `ConcreteA.N.nsplitUniv`).
* `CoverAt4 F tS` — a cover pin: `∃ pn, CoverOK4 pn` (`KID4Defs.lean:226`; `cover.md:30–52`).
  Owner ConcreteB stage 2 with CA-1's generator (cover §3 classes; SC-COVER `arrows_card`).
* `B25iAt4 F tS` — **(B25)(i)** `Φ v4(u,1,1) = 𝒞(u)` at `ext = 1` (`combination.md:21`, with the exterior
  factor divided out).  **This is K-ID-EXPAND proper: OPEN, owner ConcreteB stage 2, blocked on CA-1**
  (the true generator `Gn` and values `Vl` are defined nowhere yet; `CONCRETEA-design.md` §0.1).

## The K-ID-EXPAND DAG (route form, `RouteAt4`)
The v3 route objects carry over **verbatim** (they never read the universe): `KIDPin`, `UnmOK`, `ExpandOK`,
`LayerData`, `LayerData.RouteOK` and the root theorem `SC.KID.kid_route : KIDRouteStmt` (`KIDFinal.lean:590`,
with the root `kid_k10_cont`, `b22_alt_expand`).  `RouteAt4 F tS` asks, per live path, for a pin with
`CoverOK4 ∧ UnmOK` and layer data with `RouteOK`; the six `RouteOK` clauses are the source's undeformed
equalities (pivots §4, words §§2–4, projection §§1–3, shortening (Z4), placement (B22), cover §§1–4).
`RouteAt4` is a **work list** for stage 2, not a delivered interface: its middle clauses are sum-level and can be
bypassed by an existential `L` (KID-design §8 R6), so stage 2 must supply `L` and the pin as definitions.

No existing module is edited.  Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

section Props

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd)

/-- **Split well-formedness at the family** (named; owner ConcreteA, CA-1 normal form): `SplitUnivOK`
(`KIDDefs.lean:153`; `placement.md:49`) on Φ v4's recorded universe `pieceSet4` at every live path of every
admissible instance with `1 ≤ t`, at `Π = SCB25.piBare`, for every hidden datum. -/
def SplitAt4 (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      ∀ η : Hid2.Hid (F.inst p x).K (F.inst p x).X.toV2,
        SC.KID.SplitUnivOK (F.inst p x).K
          ((mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
            (SCB25.piBare x.P)).toIn2.filt (w, ρ) η)
          ((mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
            (SCB25.piBare x.P)).pieceSet4 (F.inst p x).K x.t)

/-- **A cover pin at the family** (named; owner ConcreteB stage 2 with CA-1's generator): K-ID v4's
`CoverOK4` (`KID4Defs.lean:226`; `cover.md:30–52`) for some pin, at every live path of every admissible
instance with `1 ≤ t`, at `Π = SCB25.piBare`. -/
def CoverAt4 (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      ∃ pn : SC.KID.KIDPin (F.inst p x).K (F.inst p x).X (F.inst p x).Tag,
        SC.KID.CoverOK4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P) w ρ pn

/-- **(B25)(i) at the family = K-ID-EXPAND proper** (named; OPEN; owner ConcreteB stage 2, blocked on CA-1's
data): `Φ v4(u,1,1) = 𝒞(u)` at exterior factor `1` (`combination.md:21`: `Φ(u,1,1) = M_T c_* U 𝒞(u)` with the
exterior factor `M_T c_* U` divided out; `kid4Hyps_iff`'s third clause, `KID4Final.lean:303`) at every live
path of every admissible instance with `1 ≤ t`, at `Π = SCB25.piBare` and window `p.R`. -/
def B25iAt4 (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w → ∀ u : Fin 3 → ℂ,
      (mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P)).phi (F.inst p x).K x.t 1 (w, ρ) u 1 1 =
        evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Qd p.R x.t w ρ)

/-- **The K-ID-EXPAND work list in route form** (stage 2; not a delivered interface, see the module
docstring): per live path, a pin with `CoverOK4` and the v3 `UnmOK` (`KIDDefs.lean:428`, verbatim) and
layer data with the v3 `LayerData.RouteOK` (`KIDDefs.lean:620`, verbatim). -/
def RouteAt4 (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      ∃ (pn : SC.KID.KIDPin (F.inst p x).K (F.inst p x).X (F.inst p x).Tag)
        (L : SC.KID.LayerData (F.inst p x).K x.P w (F.inst p x).X),
        SC.KID.CoverOK4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P) w ρ pn ∧
        SC.KID.UnmOK (F.inst p x).K x.P (F.inst p x).X pn ∧
        L.RouteOK Qd p.R ρ (F.inst p x).Gn (SCB25.piBare x.P) pn

end Props

/-! ## Proved glue (Hc-independence of the v4 objects; constants) -/

/-- The per-instance constants satisfy `Ok` (`ReadoutAsmDefs.lean:56`, **proved**). -/
theorem inst_K_ok {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (hK : F.K2.Ok) (p : Par)
    (x : Instc d) : (F.inst p x).K.Ok :=
  (withHc_ok F.K2 (F.inst p x).Hc).mpr hK

end CritFPTAS.ConcreteB4
