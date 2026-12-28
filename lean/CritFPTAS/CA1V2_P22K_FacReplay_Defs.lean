import CritFPTAS.CA1V2_P22K_A1_2_Local

/-!
# CA-1 v2, P22K-A1_2. `FacReplay`: the two sub-pieces (p22k-FacReplay)

Status report: `scratch/p7k-status/P22-A1_2.md`.
Target: `FacReplay` (CA1V2_P22K_A1_2_Factors.lean:49).

`D8.replayFactor` (CA1V2_D8.lean:57) is a sign times an average over side permutations of an
indicator times a table product. The outer transport (`CA1V2_P22K_FacReplay_Outer.lean`)
reindexes the average by rotating time by `k`, moves the indicator (sides, `imageSlot`,
`resolved`) and the physical spins (`D3.physical`) through the window of `window_raw`. What
is left is stated here, under the hypotheses `Setting` of `FacReplay`:

* `ReplayCore`: the table products of the two local replays agree at any two spin tables
  that agree, at offset `k`, on the positions `[first-1, last+1]` (path spins) and
  `[first, last]` (side spins) of the source part. This is the shifted lock-step of
  `D4.localLayer` together with the locality of the tables of a part.
* `SidesCore`: the retained sides of a part of a record have their pivots in
  `[first, last]`.

No piece is assumed inside a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)

/-- **ReplayCore.** Under `Setting`, the table products read by `D8.replayFactor` of the two
local replays agree at spin tables that agree at offset `k` on the reads of the source part. -/
def ReplayCore : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t) (I J : CA2.Part d x.t) (k : ℕ),
    Setting hd Q ε h p x u a b I J k → ∀ (f : D11.Priorities x m) (lI lJ : D3.Layer d),
    D4.localLayer Q (plan hd Q ε h).block.g p.R (D3.draw a (prio x a f)) I.hist = some lI →
    D4.localLayer Q (plan hd Q ε h).block.g p.R (D3.draw b (prio x b f)) J.hist = some lJ →
    ∀ σI σJ : D3.Spins d,
      (∀ i, I.recd.base.first ≤ i + 1 → i ≤ I.recd.base.last + 1 → σJ.a (i + k) = σI.a i) →
      (∀ i j, I.recd.base.first ≤ i → i ≤ I.recd.base.last → σJ.z (i + k) j = σI.z i j) →
      ((SC.Phi.words J.hist.work).map fun v => lJ.free v σJ).prod *
          (lJ.frozen.map fun z => z.2 σJ).prod =
        ((SC.Phi.words I.hist.work).map fun v => lI.free v σI).prod *
          (lI.frozen.map fun z => z.2 σI).prod

/-- **SidesCore.** The retained sides of a part of a record lie in its span `[first, last]`. -/
def SidesCore : Prop :=
  ∀ {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (q : D11.Record L p x),
    2 ≤ d → 1 ≤ p.R → 2 ≤ L.block.g → x.P.live w → q ∈ D11.records L p x w →
    ∀ I ∈ q.parts, ∀ y ∈ D8.sides I.hist,
      I.recd.base.first ≤ y.piv ∧ y.piv ≤ I.recd.base.last

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
