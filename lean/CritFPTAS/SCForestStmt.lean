import CritFPTAS.SCForestDefs

/-!
# SC-FOREST (obligation `scforest`): the export statements as propositions (sorry-free interface)

For interface-first scheduling (`LOCAL_WORKFLOW.md` §4c): downstream obligations (SPARSE-CORE, SC-ARMS,
CUTS-PRE) import this module (which imports only the sorry-free `SCForestDefs`) and take the statement
they need as an explicit hypothesis. Each proposition is the verbatim statement of the frozen target of
the same name in `SCForest.lean` (frozen v2; report §§5, 10), and the scratch check
shows `forest_bundle hd : ForestBundleStmt d` etc. by `exact` (v2: `StmtCheck` in
`scratch/scforest/plan/`). POS-0 needs no interface module: it is
proved outright (`SCPos0.pos0_bundle`, sorry-free).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

/-- Statement of `SCForest.forest_bundle` (all exports with one charge; v2: with the low-chord
conjunct of the statement review). -/
def ForestBundleStmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            (∀ h : ℕ, 1 ≤ h → crowdW (exH P l) (exX P l) d par h ≤ C₂ * h * Z w) ∧
            (∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
              sameW (exH P l) (exX P l) d par asg ≤ C₂ * Z w) ∧
            |signedE (exH P l) (exX P l) d par| ≤ C₂ * Z w ∧
            (∀ L : ℕ, |signedEL (exH P l) (exX P l) d par L| ≤ C₂ * ((L : ℝ) + 2) * Z w) ∧
            (∀ Y ⊆ exX P l, |∑ i ∈ Y, ∑ j ∈ Y, NMat (exH P l) (exX P l) d par i j| ≤
              C₂ * (Z w + ((exX P l \ Y).card : ℝ))) ∧
            (∀ h : ℕ, 1 ≤ h → lowW (exH P l) (exX P l) d par h ≤ C₂ * ((h : ℝ) + 1) * Z w)

/-- Statement of `SCForest.forest_F1` (forest.md Proposition 2, (F1)). -/
def ForestF1Stmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ h : ℕ, 1 ≤ h → crowdW (exH P l) (exX P l) d par h ≤ C₂ * h * Z w

/-- Statement of `SCForest.forest_sameOwner` (forest.md §1; arms.md:26). -/
def ForestSameOwnerStmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            ∀ asg : V → V, IsAssignment P.GS l.toFinset (exX P l) asg →
              sameW (exH P l) (exX P l) d par asg ≤ C₂ * Z w

/-- Statement of `SCForest.forest_F11` (forest.md Proposition 4, (F11)). -/
def ForestF11Stmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            |signedE (exH P l) (exX P l) d par| ≤ C₂ * Z w ∧
            ∀ L : ℕ, |signedEL (exH P l) (exX P l) d par L| ≤ C₂ * ((L : ℝ) + 2) * Z w

/-- Statement of `SCForest.sparse_S2` (sparse.md (S2), both halves). -/
def SparseS2Stmt (d : ℕ) : Prop := ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (wpre w t ht) →
          let l := barePath P (wpre w t ht)
          ∀ par : V → Option V, IsBFSForest (exH P l) (exX P l) par →
            (∀ h : ℕ, 1 ≤ h → crowdW (exH P l) (exX P l) d par h ≤ C₂ * h * Z w) ∧
            ∀ Y ⊆ exX P l, |∑ i ∈ Y, ∑ j ∈ Y, NMat (exH P l) (exX P l) d par i j| ≤
              C₂ * (Z w + ((exX P l \ Y).card : ℝ))

end SCForest
end CritFPTAS
