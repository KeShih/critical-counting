import CritFPTAS.SCN10Defs

/-!
# SCN10 (obligation `scn10`), plan v1: one new definition and the `may_assume` propositions
(sorry-free; definitions only)

Design log: `formalization/reports/SCN10-design.md` §9 (parallel proving plan, round 1).

This module contains **only definitions** (no theorem, no `sorry`, no axiom):

* `angLev` — the angular level mass of the ordered-deletion tree (`levels.md:133`, "each internal
  step of the angular first moment contracts by `e^{−c_T s}`"), used by the three plan-v1 sub-nodes
  `row_sqrt_le`, `angLev_nonroot_le`, `opMass_le_angLev` into which the frozen node `var_opMass_le`
  is split (statements in `SCN10Sub.lean`);
* one proposition `Stmt.<node>` per frozen node that another node's proof may assume
  (`may_assume`, design log §9.3).  Each body is the frozen statement of that node
  (`SCN10Nodes.lean` for the round-0 nodes, `SCN10Sub.lean` for the plan-v1 sub-nodes) with the
  section variables and the node's own binders quantified **in the same order**, so that the
  frozen theorem itself is a proof (`@CritFPTAS.SCN10.<node> : Stmt.<node>`, checked in the plan
  check `scratch/scn10/plan/PlanCheck.lean`).

Node proof files take `(H_<other> : Stmt.<other>.{uV})` hypotheses (universe of their vertex
type) and import this module (through `SCN10Lemmas`), never the templates `SCN10Nodes`,
`SCN10Sub`, `SCN10`.
-/

noncomputable section

set_option linter.unusedSectionVars false

universe uV

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

/-! ## The angular level mass (plan v1, split of `var_opMass_le`) -/

section AngLev

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Angular level mass** of the ordered-deletion tree below the node `(R, v)` with fuel `n`:
the sum, over the tree paths `(R, v) = (R₀, v₀) → (R₁, v₁) → ⋯ → (R_l, v_l)` of length `l` (the
children of a node `(R', v')` are `SCGen.kids (R' − v') (ord R' v')`), of
`∏_{h=1}^{l} √(p_{h−1} p_h)`, `p_h = occ_{R_h}(v_h)` (`SCGen.occf`).  The value is `1` at `l = 0`
and `0` when the fuel runs out before length `l`. -/
def angLev (b : V → ℝ) (ord : Finset V → V → List V) : ℕ → Finset V → V → ℕ → ℝ
  | _, _, _, 0 => 1
  | 0, _, _, _ + 1 => 0
  | n + 1, R, v, l + 1 => ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
      Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2) * angLev b ord n p.1 p.2 l)).sum

end AngLev

/-! ## `may_assume` propositions (bodies = frozen statements, binders in the frozen order) -/

namespace Stmt

/-- Frozen `SCN10Nodes.hellG_hcE_le` (MINKOWSKI). -/
def hellG_hcE_le : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (φ ψ : Finset V → ℝ),
      hellG (hcE G b T (fun J => φ J ^ 2)) (hcE G b T (fun J => ψ J ^ 2)) ≤
        hcE G b T (fun J => (φ J - ψ J) ^ 2)

/-- Frozen `SCN10Sub.hellG_chain_le` (CHAIN-TRI, plan v1). -/
def hellG_chain_le : Prop :=
  ∀ (k : ℕ) (a : ℝ) (bs : ℕ → ℝ),
    hellG a (bs 0) ≤ ((k : ℝ) + 1) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j))

/-- Frozen `SCN10Nodes.hEdge_bound` (EDGE-BOUND). -/
def hEdge_bound : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u : ℝ},
    0 < u → ∀ [Fintype V], (∀ v, G.degree v ≤ d + 1) → ∀ (f : Finset V → ℝ),
      ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 → ∀ x ∈ T,
        hEdge G u T x f ≤ hcE G (fun _ => u) T (fun J =>
          ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z)

/-- Frozen `SCN10Nodes.entStep_le_var` (CHI2). -/
def entStep_le_var : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) →
      entStep M A k g ≤ stepVar M A k g / M.postE A k g

/-- Frozen `SCN10Nodes.postE_succ_ratio` (DISC-RATIO). -/
def postE_succ_ratio : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → M.ε < 1 → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) →
      (1 - M.ε) ^ M.S.card * M.postE A k g ≤ M.postE A (k + 1) g ∧
        M.postE A (k + 1) g ≤ ((1 - M.ε) ^ M.S.card)⁻¹ * M.postE A k g

/-- Frozen `SCN10Nodes.postE_pin_set` (PIN-SET). -/
def postE_pin_set : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) {N : Finset V}, Disjoint N A → ∀ (g : Finset V → ℝ),
      M.postE A k (fun I => setInd N I * g I) = M.postE A k (setInd N) * M.postE (A ∪ N) k g

/-- Frozen `SCN10Sub.varStep_empty` (VAR-EMPTY, plan v1). -/
def varStep_empty : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) →
      4 * (M.S.card : ℝ) * M.ε ≤ 1 →
        M.transProb A k ∅ * (M.postE (A ∪ ∅) (k + 1) g - M.postE A k g) ^ 2 ≤
          2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2

/-- Frozen `SCN10Sub.varStep_single` (VAR-SINGLE, plan v1). -/
def varStep_single : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → M.B = M.S → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) → ∀ {c : ℝ},
      0 < c → c ≤ 1 → 4 * (M.S.card : ℝ) * M.ε ≤ c →
      (∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) →
        ∑ z ∈ M.B, M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - M.postE A k g) ^ 2 ≤
          M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - M.postE A k g) ^ 2 +
            8 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c

/-- Frozen `SCN10Sub.varStep_multi` (VAR-MULTI, plan v1). -/
def varStep_multi : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → M.B = M.S → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) → ∀ {c : ℝ},
      0 < c → c ≤ 1 → 4 * (M.S.card : ℝ) * M.ε ≤ c →
      (∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) →
        ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card),
            M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - M.postE A k g) ^ 2 ≤
          3 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2

/-- Frozen `SCN10Nodes.varStep_le` (VAR-STEP). -/
def varStep_le : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {M : ClockData V}, M.Valid → M.B = M.S → ∀ {A : Finset V},
    A ∈ indepSets M.G M.S → ∀ (k : ℕ) (g : Finset V → ℝ), (∀ I, 0 ≤ g I) → ∀ {c : ℝ},
      0 < c → c ≤ 1 → 4 * (M.S.card : ℝ) * M.ε ≤ c →
      (∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) →
        stepVar M A k g ≤
          M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - M.postE A k g) ^ 2 +
            16 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2

/-- Frozen `SCN10Nodes.occ_lower` (OCC-LOWER). -/
def occ_lower : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} [Fintype V],
    (∀ v, G.degree v ≤ d + 1) → ∀ {lam Λ : ℝ}, 0 < lam → lam ≤ Λ → ∀ (T : Finset V)
      {N : Finset V}, N ∈ indepSets G T →
        (lam / (1 + Λ) ^ (d + 2)) ^ N.card ≤ hcE G (fun _ => lam) T (setInd N)

/-- Frozen `SCN10Nodes.hcEnt_nonneg` (ENT-NONNEG). -/
def hcEnt_nonneg : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (g : Finset V → ℝ), (∀ J ∈ indepSets G T, 0 ≤ g J) →
      0 ≤ hcEnt G b T g

/-- Frozen `SCN10Nodes.Phi_grid` (PHI-GRID). -/
def Phi_grid : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    {lam τ : ℝ}, 0 ≤ lam → 0 ≤ τ → ∀ {j : ℕ}, 0 < j → ∀ (g : Finset V → ℝ),
      Phi (n10Clock G S lam (1 - Real.exp (-(τ / j)))) j g = resEnt G lam τ S g

/-- Frozen `SCN10Sub.postEnt_step` (STEP-RECORD, plan v1). -/
def postEnt_step : Prop :=
  ∀ {V : Type uV} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ},
    2 ≤ d → ∀ {T₀ : ℝ}, 1 ≤ T₀ → ∀ {Cg : ℝ}, 0 < Cg → OccGapBound.{uV} d T₀ Cg →
    (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) {t ε : ℝ}, 0 < t → t ≤ 1 → 0 < ε → ε < 1 →
    4 * (S.card : ℝ) * ε ≤ occLowC d T₀ → 2 * ε * Cg ≤ t * occLowC d T₀ →
    ∀ (k : ℕ), t + gridT ε k ≤ T₀ → ∀ (g : Finset V → ℝ), (∀ J, 0 ≤ g J) →
    ∀ {A : Finset V}, A ∈ indepSets G S →
      postEnt (n10Clock G S (lamc d * Real.exp (-t)) ε) A k g ≤
        (1 + (2 * Cg / occLowC d T₀) * ε / (t + gridT ε k)) *
          (∑ N ∈ (n10Clock G S (lamc d * Real.exp (-t)) ε).B.powerset,
              (n10Clock G S (lamc d * Real.exp (-t)) ε).transProb A k N *
                postEnt (n10Clock G S (lamc d * Real.exp (-t)) ε) (A ∪ N) (k + 1) g +
            16 * (S.card : ℝ) ^ 2 * ε ^ 2 *
              (n10Clock G S (lamc d * Real.exp (-t)) ε).postE A k g / occLowC d T₀ ^ 2)

/-- Frozen `SCN10Nodes.Phi_step` (STEP). -/
def Phi_step : Prop :=
  ∀ {V : Type uV} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ},
    2 ≤ d → ∀ {T₀ : ℝ}, 1 ≤ T₀ → ∀ {Cg : ℝ}, 0 < Cg → OccGapBound.{uV} d T₀ Cg →
    (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) {t ε : ℝ}, 0 < t → t ≤ 1 → 0 < ε → ε < 1 →
    4 * (S.card : ℝ) * ε ≤ occLowC d T₀ → 2 * ε * Cg ≤ t * occLowC d T₀ →
    ∀ (k : ℕ), t + gridT ε k ≤ T₀ → ∀ (g : Finset V → ℝ), (∀ J, 0 ≤ g J) →
      Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) k g ≤
        (1 + (2 * Cg / occLowC d T₀) * ε / (t + gridT ε k)) *
          (Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) (k + 1) g +
            16 * (S.card : ℝ) ^ 2 * ε ^ 2 * hcE G (fun _ => lamc d * Real.exp (-t)) S g /
              occLowC d T₀ ^ 2)

/-- Frozen `SCN10Nodes.hcE_tilt` (TILT). -/
def hcE_tilt : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (h : V → ℝ) (θ : ℝ) (F : Finset V → ℝ),
      hcE G b T (fun J => Real.exp (θ * linStat h J) * F J) =
        hcE G b T (fun J => Real.exp (θ * linStat h J)) * hcE G (tiltAct b h θ) T F

/-- Frozen `SCN10Nodes.hcVar_lin` (VAR-LIN). -/
def hcVar_lin : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (h : V → ℝ),
      hcVar G b T (linStat h) = ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcCov G b T (occ x) (occ y)

/-- Frozen `SCN10Nodes.logmgf_le` (TAYLOR). -/
def logmgf_le : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (h : V → ℝ) {M : ℝ},
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, hcVar G (tiltAct b h θ) T (linStat h) ≤ M) →
        Real.log (hcE G b T (fun J => Real.exp (linStat h J))) ≤ hcE G b T (linStat h) + M / 2

/-- Frozen `SCN10Nodes.dv_hc` (DV-HC). -/
def dv_hc : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ (T : Finset V) (g : Finset V → ℝ), (∀ J, 0 ≤ g J) →
      0 < hcE G b T g → ∀ (F : Finset V → ℝ),
        hcE G b T (fun J => g J * F J) / hcE G b T g ≤
          hcEnt G b T g / hcE G b T g + Real.log (hcE G b T (fun J => Real.exp (F J)))

/-- Frozen `SCN10Sub.row_sqrt_le` (ROW-C5T, plan v1). -/
def row_sqrt_le : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}, 2 ≤ d →
    ∀ {s : ℝ}, 0 < s → ∀ {b : V → ℝ}, (∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2))) →
    ∀ {ord : Finset V → V → List V}, SCGen.IsSlotOrder G ord → ∀ {R : Finset V} {v : V},
      v ∈ R → (ord R v).length ≤ d →
        ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
            Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2))).sum ≤
          Real.exp (-(SCAng.scH d * (s / 2)))

/-- Frozen `SCN10Sub.angLev_nonroot_le` (ROW-LEVELS, plan v1). -/
def angLev_nonroot_le : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}, 2 ≤ d →
    ∀ [Fintype V], (∀ v, G.degree v ≤ d + 1) → ∀ {s : ℝ}, 0 < s → ∀ {b : V → ℝ},
    (∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2))) →
    ∀ {ord : Finset V → V → List V}, SCGen.IsSlotOrder G ord →
      ∀ (n : ℕ) (R : Finset V) (v : V), v ∈ R → (∃ w, G.Adj v w ∧ w ∉ R) → ∀ l : ℕ,
        angLev G b ord n R v l ≤ Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ)))

/-- Frozen `SCN10Sub.opMass_le_angLev` (ROW-SQRT-PATHS, plan v1). -/
def opMass_le_angLev : Prop :=
  ∀ {V : Type uV} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ},
    (∀ v, 0 ≤ b v) → ∀ {ord : Finset V → V → List V}, SCGen.IsSlotOrder G ord →
    ∀ {T : Finset V} {x : V}, x ∈ T → ∀ (l : ℕ),
      SCGen.varf G b T x * opMass G b ord T x l ≤ angLev G b ord (T.card + 1) T x l

end Stmt

end CritFPTAS.SCN10
