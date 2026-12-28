import CritFPTAS.SCHrelN_un_route

/-!
# schrel node `hrel_un_core` (a genuine unshifted witness passes (G3) test 1)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.hrel_un_core`
(frozen v1, sha256 `00f6ae21…cb8c`).  Proved here as `CritFPTAS.SC.Hrel.N.hrel_un_core` with the
verbatim type; it uses the proved node `N.un_route` (file `SCHrelN_un_route.lean`).

Source: `cover.md:56–58` (the initial-run restriction and the splice argument: "A natural result
would have used none of the second path and at least `j−i−D_0` initial natural steps of the first.
This contradiction proves the first test of (G3)").

Proof: both named prefixes are simple walks from their issuers (`legPrefix_simple`: root `leg_head`,
`i1c`); `N.un_route` turns the witness connector into a simple splice route; the root FILTER
lemma `Filter.filter_a` (R04 Lemma F (a), proved from (I1a), (I2), (I3), (D2), (D4*) and R04
Lemma C) says that **no** splice of the two prefixes along a connector of at most `D_c` edges is the
natural route.
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- **Node `hrel_un_core`** (proof of the frozen statement). -/
theorem hrel_un_core (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₁ r₂ : X.Row)
    (E L : List V) (hw : X.IsUnW Dc r₁ r₂ E L) (hlt : X.pos r₁ < X.pos r₂) :
    G3Un X Dc (X.pos r₁) (X.pos r₂) E L := by
  have hfa := Phi.Filter.filter_a X hX r₁ r₂ E L hw hlt
  obtain ⟨-, -, -, -, hE, hL, κ, hκw, hκ0, hκ1, hκl⟩ := hw
  obtain ⟨hEn, hEw, hEh⟩ := legPrefix_simple X hX r₁ E hE
  obtain ⟨hLn, hLw, hLh⟩ := legPrefix_simple X hX r₂ L hL
  obtain ⟨p, q, μ, hp, hq, hμw, hμ0, hμ1, hμl, hroute⟩ :=
    un_route hEn hEw hLn hLw hκw hκ0 hκ1 hκl
  exact ⟨hlt, pos_le_N X hX r₂, hEh, hLh, ⟨κ, hκw, hκ0, hκ1, hκl⟩, p, q, μ, hp, hq, hμw, hμ0,
    hμ1, hμl, hroute, hfa.2 p q μ hp hq hμw hμ0 hμ1 hμl⟩

end CritFPTAS.SC.Hrel.N
