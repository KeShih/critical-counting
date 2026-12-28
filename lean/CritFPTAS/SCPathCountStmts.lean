import CritFPTAS.SCPathCountDefs

/-!
# PATHCOUNT-N1: Prop forms of the open node statements (sorry-free; parallel round 1)

Design report: `formalization/reports/SCTRANSPORT-design.md` §14. For every frozen node `X` of
`SCPathCountNodes.lean` (statement-review round 1 version), `XStmt d : Prop` is the statement of
`X` after its leading `{d : ℕ} (hd : 2 ≤ d)`, with the remaining parameters as `∀` binders
(verbatim text). `StmtCheck.lean` proves `XStmt d = type_of% (@X d hd)` by `rfl`.

A node proof file `SCPathCountN_<x>.lean` proves
`theorem <x>_proof {d : ℕ} (hd : 2 ≤ d) (h_<y> : YStmt d) … : XStmt d` with exactly the
`may_assume` hypotheses of report §14, importing only sorry-free modules (`SCPathCountDefs`,
`SCPathCountStmts`, `SCPathCountBasic`, `SCTransportBasic`, `SCTransportDefs`, root modules).

Definitions only (no theorem).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

/-- Prop form of the frozen node `n1_core_len` (`[N1CA]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1CAStmt d` is checked to be `type_of% (@n1_core_len d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1CAStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
          corePairLen G d P l ≤ C * ∑ j ∈ range P.length, ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s

/-- Prop form of the frozen node `n1_leaf_len` (`[N1LA]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1LAStmt d` is checked to be `type_of% (@n1_leaf_len d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1LAStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
          pairLen G d P l ≤ corePairLen G d P l +
            C * (∑ j ∈ range P.length,
                  (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) +
                ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l' +
                ∑ x ∈ P.toFinset, cycleSum G d x)

/-- Prop form of the frozen node `n1_det_a` (`[N1DA]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1DAStmt d` is checked to be `type_of% (@n1_det_a d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1DAStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
          l ≤ Fintype.card V →
          pairLen G d P l ≤
            C * (1 + (l : ℝ)) ^ 2 * (1 + lCharge G d P + ∑ x ∈ P.toFinset, cycleSum G d x)

/-- Prop form of the frozen node `n1_core_disc` (`[N1CB]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1CBStmt d` is checked to be `type_of% (@n1_core_disc d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1CBStmt (d : ℕ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
          corePairDisc G d η P ≤ C * jCharge G d η P

/-- Prop form of the frozen node `n1_leaf_disc` (`[N1LB]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1LBStmt d` is checked to be `type_of% (@n1_leaf_disc d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1LBStmt (d : ℕ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
          pairDisc G d η P ≤ corePairDisc G d η P +
            C * (∑ j ∈ range P.length,
                  (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) +
                corePairDisc G d η P + ∑ x ∈ P.toFinset, cycleSum G d x)

/-- Prop form of the frozen node `n1_det_b` (`[N1DB]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1DBStmt d` is checked to be `type_of% (@n1_det_b d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1DBStmt (d : ℕ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
          pairDisc G d η P ≤
            C * (1 + lCharge G d P + jCharge G d η P + ∑ x ∈ P.toFinset, cycleSum G d x)

/-- Prop form of the frozen node `n1_cost_L` (`[N1L]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1LStmt d` is checked to be `type_of% (@n1_cost_L d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1LStmt (d : ℕ) : Prop :=
  IsPathCost d (fun _ _ _ G _ P => 1 + lCharge G d P)

/-- Prop form of the frozen node `n1_jcond` (`[N1JC]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1JCStmt d` is checked to be `type_of% (@n1_jcond d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1JCStmt (d : ℕ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η),
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (τ : List V), τ ∈ liveSet G a →
          ∑ l ∈ sufCls G a τ, liveWt d l * (∑ s ∈ Icc 1 (Fintype.card V),
              Real.exp (-η * s) * Jalt G d l.reverse (l.length - 1 - s) s) ≤
            M * liveWt d τ

/-- Prop form of the frozen node `n1_cost_J` (`[N1J]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`N1JStmt d` is checked to be `type_of% (@n1_cost_J d hd)` by `rfl` (`StmtCheck.lean`). -/
def N1JStmt (d : ℕ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η),
    IsPathCost d (fun _ _ _ G _ P => 1 + jCharge G d η P)

end SCPathCount
end CritFPTAS
