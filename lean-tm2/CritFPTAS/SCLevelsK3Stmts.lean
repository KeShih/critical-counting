import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCProjDefs

/-!
# SC-LEVELS, the (K3) bridge statement (sorry-free; repair 2026-12-25 noon)

Obligation `sclevels`; design log `formalization/reports/SCLEVELS-design.md` ("Statement repair
(2026-12-25 noon)", item 4).  INTERFACES.md blocking mismatch 4: `K3Iface` (cuts, with a coefficient
bound) against SC-PROJECTION's `k3_graph` (layout trees `PTree`/`Realize`, no bound).

**Decision.**  The coefficient bound is carried by the SC-LEVELS interface `K3Iface`, in cut
vocabulary (`SCLevelsStmts.lean`, unchanged text).  It is (K3) with the (K6) first bound, which
(N7)/(N8) consume at cuts (`levels.md:91`).  The passage from SC-PROJECTION has real content: the
cut-to-layout construction, `fcCut = yUX` at a vacant predecessor, `hcD = hbRes`, the regrouping
`Cz v = Σ_{lab γ = v} k3C`, its flip invariance, and the bound transfer.  It is therefore a frozen
node, `N.k3_bridge : K3BridgeStmt d` (`SCLevelsNodes.lean`), whose premises are SC-PROJ statements:
* `K3GraphProp`: the type of `SC.Proj.k3_graph` (`SCProjNodes.lean:316`, frozen `scproj`, sha256
  `2cc5855b…`), verbatim;
* `K3COmitProp`: the type of `SC.Proj.k3C_omit` (`SCProjNodes.lean:217`, same file), verbatim; it is
  needed for the flip invariance of the regrouped coefficients;
* `K6FirstBalProp`: the (K6) first bound at **every balance constant `K`**, i.e. `SC.Proj.K6First`
  (`SCProjDefs.lean:502`, frozen sha256 `d9edea71…`) with `Balanced 4` replaced by `Balanced K`.
  **INTERFACE-PENDING, owner SC-PROJECTION.**  The frozen `K6First` fixes balance `4`, which does not
  cover the nested trees of (N7)/(N8): truncation keeps the balance of the original cut, but promotion
  only preserves it "up to a constant" (`levels.md:253`), and [WIN] gives balance `2K`.  The source's
  block constants depend on the balance ratio (`projection.md:19` "The local ratio of maximum to
  minimum remaining depth bounds the depth of the last piece").  At `K = 4`, `K6FirstBal` is
  `K6First` by `rfl`.

The bodies of `K3GraphProp`, `K3COmitProp`, `K6FirstBal` and `K6FirstBalProp` are, token for token,
those of COMP-T11's `CompT11.{K3GraphCopy, K3COmitCopy, K6FirstB, K6FirstBalIface}`
(`CompT11Defs.lean`), so T11's planned target `CompT11.k3Iface_of_proj` discharges `N.k3_bridge`.

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLevels

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj

/-- **(K3), graph form**: verbatim the type of `SC.Proj.k3_graph` (`SCProjNodes.lean:316`, frozen
`scproj`). -/
def K3GraphProp : Prop :=
  ∀ {n : ℕ}, 2 ≤ n + 1 → ∀ {L b : ℕ}, 1 ≤ L → 2 ≤ b → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (T0 : PTree n) (stopped : Pos n → Bool),
    StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (R : Realize G u (actT b T0 stopped st))
    (ω : Finset V), ω ∈ CritFPTAS.indepSets G univ →
    yUX (decide (u ∈ ω)) (pullS R.lab ω) =
      (pN n - tv (actT b T0 stopped st) (pullS R.lab ω) []) * (1 - bv (decide (u ∈ ω))) +
        ∑ z ∈ nodes (actT b T0 stopped st),
          k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none (decide (u ∈ ω))
              (pullS R.lab ω) z *
            (match R.lab z with
              | some v => SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v ω
              | none => 0)

/-- **(K3), omission of the own spin**: verbatim the type of `SC.Proj.k3C_omit`
(`SCProjNodes.lean:217`, frozen `scproj`, node K3-OMIT). -/
def K3COmitProp : Prop :=
  ∀ {n : ℕ} (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n), z ∈ nodes T → ∀ (b : Bool),
    k3C L T isReg ov σu (Function.update σ z b) z = k3C L T isReg ov σu σ z

/-- **`K6First` at balance constant `K`** (`SCProjDefs.lean:502` with `Balanced 4` replaced by
`Balanced K`). -/
def K6FirstBal (n K : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced K T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool), TFeas (actT b T0 stopped st) σu σ →
      ∀ z : Pos n,
        |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z| ≤
          C * dpow n (α * z.length)

/-- At `K = 4` this is the frozen `K6First` (definitional). -/
theorem k6FirstBal_four (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) :
    K6FirstBal n 4 α L b C = K6First n α L b C := rfl

/-- **(K6), first bound, at every balance constant** (INTERFACE-PENDING, owner SC-PROJECTION;
`projection.md:83` "`|K| ≤ C_α d^{−α|Γ|}`", `projection.md:19`): the guard `∀α<1 ∃L₀ ∃b₀` of the
frozen (K6), with the balance constant `K` quantified first (constants before inputs, P16). -/
def K6FirstBalProp : Prop :=
  ∀ {n : ℕ}, 2 ≤ n + 1 → ∀ (K : ℕ) (α : ℝ), α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b → ∃ C : ℝ, 0 ≤ C ∧ K6FirstBal n K α L b C

/-- **[K3-BRIDGE]** (`projection.md:12, 62, 83`; INTERFACES.md mismatch 4): SC-PROJECTION's graph
form of (K3), its omission node and the (K6) first bound at every balance constant give the cut form
`K3Iface` that (N7)/(N8) consume.  Frozen node `N.k3_bridge`. -/
def K3BridgeStmt (d : ℕ) : Prop := K3GraphProp → K3COmitProp → K6FirstBalProp → K3Iface d

end CritFPTAS.SCLevels
