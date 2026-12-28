import CritFPTAS.SCBatchesStmts

/-!
# SC-BATCHES (obligation `scbatches`): the repaired [HB-BRIDGE] statement (sorry-free)

Statement repair of 2026-12-25 (design log `reports/SCBATCHES-design.md`, section "Statement repair
(HbBridge, 2026-12-25)"). The round-0 frozen `HbBridgeStmt` (`SCBatchesStmts.lean:109`, sha256
`85e723dc…`) is **false**: `N.not_hbBridgeStmt` (`SCBatchesN_hb_bridge.lean`) refutes it at `b = 0`,
`lamLo > lamc d` (then no heat tree has a site, so `HBValid` holds with `CH = 0`, while on a
single-vertex tree region with a zero-activity root the level sum at `k = 0` is `|·|^0 = 1 > 0`). The source exponent is positive: heat.md:8 "We will prove,
for some fixed `b>2`", and batches.md uses (H1) only at that `b` ("We can decrease `b>2` as needed",
cuts.md:126).

`HbBridgePosStmt` is `HbBridgeStmt` with the single hypothesis `0 < b` added **in front of the level
bound only** (its third conjunct). The representation and the omission (first two conjuncts) do not
involve the exponent and stay unconditional, exactly as proved (`N.hb_bridge_repr`,
`N.hb_bridge_omit`). So `HbBridgePosStmt d` implies the variant with `0 < b` in front of everything
(`N.hb_bridge_of_pos`), and it is proved for every `d ≥ 2` (`N.hb_bridge_proof`).

`SCBatchesStmts.lean` is a root module and is not edited here; the old `HbBridgeStmt` stays there
(it is a definition that no root theorem uses). All non-root consumers (`SCBatchesNodes`,
`SCBatches`, `SCBatchesN_decomp`, `SCBatchesN_coef_form`, `SCBatchesN_coef_omit`, SC-OVERLAP's
`N.coef`, `N.coef_proof`, `p13`) take `HbBridgePosStmt` instead.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCBatches

/-- **[HB-BRIDGE] (H1) on a tree region of the graph, positive exponent** (batches.md:174 "In (J5)
apply (H1) to the centered starting difference, including the incoming neighbor when random. The
batch tree rooted there may include all the previously retained side trees and the initial pin";
:184 "Expand `Z_w` by (H1) on its descendant tree with parent fixed vacant … They omit the tested
spin and give the correct full heat-bath difference"; heat.md:8 "for some fixed `b>2`"; cuts.md:3
with heat.md §4, the spatial Markov property): for a valid provider, on a tree region the graph field
`hbField` represents the centered root/neighbour observable by the heat-bath residuals of the graph
law, omits the tested spin, and, for a positive exponent `b`, has the level bound of the provider.
Identical to the round-0 `HbBridgeStmt` except for `0 < b →` before the level bound. -/
def HbBridgePosStmt (d : ℕ) : Prop :=
  ∀ (lamLo b CH : ℝ), 0 < lamLo →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
      HBValid d lamLo b CH P → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
      ∀ (I : Finset V) (r : V), TreeReg G d lamLo lam I r →
      ∀ (a0 : ℝ) (wv : V → ℝ), (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
            piB (SCProb.hcMu G lam) I
              (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
          ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ) ∧
      (∀ σ : V → Bool, ∀ ζ ∈ I,
        hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
          hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ) ∧
      (0 < b → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ k : ℕ,
        ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
            CH)

end CritFPTAS.SCBatches
