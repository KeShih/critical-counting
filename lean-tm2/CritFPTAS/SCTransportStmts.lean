import CritFPTAS.SCTransportDefs

/-!
# SC-TRANSPORT-A: Prop forms of the open node statements (sorry-free; parallel round 1)

Design report: `formalization/reports/SCTRANSPORT-design.md` §14. For every **open** frozen node
`X` of `SCTransportNodes.lean` (statement-review round 1 version), `XStmt d : Prop` is the
statement of `X` after its leading `{d : ℕ} (hd : 2 ≤ d)`, with the remaining parameters as `∀`
binders (verbatim text; `Type*` written `Type u`). The check file
`scratch/sctransport-plan/StmtCheck.lean` proves
`XStmt d = type_of% (@X d hd)` by `rfl` for every node.

**Use in the parallel round.** A node proof file `SCTransportN_<x>.lean` proves
`theorem <x>_proof {d : ℕ} (hd : 2 ≤ d) (h_<y> : YStmt d) … : XStmt d`, where the hypotheses are
exactly the `may_assume` nodes of report §14 (an acyclic graph). It imports only sorry-free modules:
`SCTransportDefs`, `SCTransportStmts`, `SCTransportBasic`, the proved node files
`SCTransportN_{res,resid,max,schur,scale,q5e}` and root modules — never `SCTransportNodes`,
`SCTransport`, `SCPathCountNodes` or `SCPathCount`.

Definitions only (no theorem); nothing here is a hypothesis of any target.
-/

set_option linter.unusedSectionVars false


namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-- Prop form of the frozen node `q2_density` (`[Q2W]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q2WStmt d` is checked to be `type_of% (@q2_density d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q2WStmt (d : ℕ) : Prop :=
  ∀ (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
        ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V),
          (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
          (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
          ∀ u : ℝ, 0 < u → ∀ z : V,
            (resolv G d u *ᵥ (fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
              (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y)) z ≤ C

/-- Prop form of the frozen node `q2r_node` (`[Q2]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q2Stmt d` is checked to be `type_of% (@q2r_node d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q2Stmt (d : ℕ) : Prop :=
  ∀ (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
        ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V) (w : ℕ → V → ℝ),
          (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
          (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
          (∀ k ∈ S, ∀ z, 0 ≤ w k z ∧
            w k z ≤ C₁ * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) →
          ∀ f : V → ℝ, ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
            C * (thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4)

/-- Prop form of the frozen node `nbMat_walk` (`[NB]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`NBStmt.{0} d` is checked to be `type_of% (@nbMat_walk.{0} d hd)` by `rfl` (`StmtCheck.lean`). -/
def NBStmt.{u} (d : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : SlotLabel G d) (j : ℕ) (v w : V),
    nbMat G d j v w = walkP σ j v w

/-- Prop form of the frozen node `greenLen_le_nbMat` (`[GN]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`GNStmt.{0} d` is checked to be `type_of% (@greenLen_le_nbMat.{0} d hd)` by `rfl` (`StmtCheck.lean`). -/
def GNStmt.{u} (d : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x y : V),
    greenLen G d j x y ≤ ((d : ℝ) + 1) / d * nbMat G d j x y

/-- Prop form of the frozen node `q3_node` (`[Q3]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q3Stmt d` is checked to be `type_of% (@q3_node d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q3Stmt (d : ℕ) : Prop :=
  ∀ (B : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ R : ℕ, 1 ≤ R → ∀ x y : V,
          ∑ j ∈ range (B * R + 1), nbMat G d j x y ≤ C * resolv G d (1 / (R : ℝ)) x y

/-- Prop form of the frozen node `sop_splice` (`[SPL]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`SPLStmt d` is checked to be `type_of% (@sop_splice d hd)` by `rfl` (`StmtCheck.lean`). -/
def SPLStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ (j : ℕ) (x : V),
          ∑ y, greenLen G d j x y * Sop G d h y ≤ C * (1 + (j : ℝ)) ^ 5 * Sop G d h x

/-- Prop form of the frozen node `sop_green` (`[SGR]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`SGRStmt d` is checked to be `type_of% (@sop_green d hd)` by `rfl` (`StmtCheck.lean`). -/
def SGRStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ M : ℝ,
          (∀ x, ∑ y, greenFn G d x y * h y ≤ M) →
            ∀ x, ∑ y, greenFn G d x y * Sop G d h y ≤ C * M

/-- Prop form of the frozen node `sop_l1` (`[SL1]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`SL1Stmt d` is checked to be `type_of% (@sop_l1 d hd)` by `rfl` (`StmtCheck.lean`). -/
def SL1Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (W : V → ℝ), (∀ y, 0 ≤ W y) →
          ∑ x, Sop G d W x ≤ C * ∑ x, W x

/-- Prop form of the frozen node `v0_bundle_node` (`[V0]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`V0Stmt d` is checked to be `type_of% (@v0_bundle_node d hd)` by `rfl` (`StmtCheck.lean`). -/
def V0Stmt (d : ℕ) : Prop :=
  ∀ (Ch : ℝ),
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
          (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
          (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
          (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
          (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
            C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
          (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y)

/-- Prop form of the frozen node `v_bundle_node` (`[V]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`VStmt d` is checked to be `type_of% (@v_bundle_node d hd)` by `rfl` (`StmtCheck.lean`). -/
def VStmt (d : ℕ) : Prop :=
  ∀ (Ch : ℝ),
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
          (∀ x, 0 < Vfun G d h W x ∧ Vfun G d h W x ≤ 1 ∧ V0 G d h x ≤ Vfun G d h W x) ∧
          (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * Vfun G d h W y ≤
            C * (1 + (j : ℝ)) ^ 5 * Vfun G d h W x) ∧
          (∀ x y, G.Adj x y → Vfun G d h W x ≤ C * Vfun G d h W y) ∧
          (∑ x, Sop G d W x ≤ C * ∑ x, W x)

/-- Prop form of the frozen node `q4_admissible` (`[Q4A]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q4AStmt d` is checked to be `type_of% (@q4_admissible d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q4AStmt (d : ℕ) : Prop :=
  ∀ (B : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (c₀ : ℝ) (h W : V → ℝ) (S : Finset V) (k : ℕ) (z : V),
          q4Maj G d c₀ B h W S k z ≤
            C * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind S) z

/-- Prop form of the frozen node `q4_floor` (`[Q4F]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q4FStmt d` is checked to be `type_of% (@q4_floor d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q4FStmt (d : ℕ) : Prop :=
  ∀ (Ch : ℝ) (B : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
          ∀ (A : Finset V) (k : ℕ) (z : V),
            0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z →
              (d : ℝ) ^ (-(C * (2 : ℝ) ^ k)) ≤ Vfun G d h W z

/-- Prop form of the frozen node `q4_overlap` (`[Q4O]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q4OStmt d` is checked to be `type_of% (@q4_overlap d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q4OStmt (d : ℕ) : Prop :=
  ∀ (Ch : ℝ) (ρ : ℕ),
    ∃ c₀s : ℝ, 0 < c₀s ∧
      ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s → ∀ B C₀ : ℕ, ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
          (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
          ∀ (A : Finset V) (z : V) (T : Finset ℕ),
            (∀ k ∈ T, ∃ z' : V, nearBy G (ρ * 2 ^ k + C₀) z z' ∧
              0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z') →
            T.card ≤ N

/-- Prop form of the frozen node `wk_step1` (`[WK1]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`WK1Stmt.{0} d` is checked to be `type_of% (@wk_step1.{0} d hd)` by `rfl` (`StmtCheck.lean`). -/
def WK1Stmt.{u} (d : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (A : Finset V),
    ((Hset G d (4 * m) s A).card : ℝ) ≤
        2 * ((A.filter (fun v => 1 / 2 < killTail G d s A m v)).card : ℝ)

/-- Prop form of the frozen node `wk_step5_trunc` (`[WK5T]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`WK5TStmt.{0} d` is checked to be `type_of% (@wk_step5_trunc.{0} d hd)` by `rfl` (`StmtCheck.lean`). -/
def WK5TStmt.{u} (d : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (k m : ℕ) (v : V),
    killTail G d ((1 / 2 : ℝ) ^ k) S m v ≤
        Real.exp (-2) + ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d S m t v

/-- Prop form of the frozen node `wk_step5_horizon` (`[WK5H]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`WK5HStmt d` is checked to be `type_of% (@wk_step5_horizon d hd)` by `rfl` (`StmtCheck.lean`). -/
def WK5HStmt (d : ℕ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ (k m : ℕ), 1 ≤ m →
          ∀ v ∈ setA G P, ∀ i : Fin P.length, (P.get i = v ∨ G.Adj (P.get i) v) →
            ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d (setA G P) m t v ≤
              C₁ / m + C₂ * wkW G d P i (2 ^ k)

/-- Prop form of the frozen node `wk_step5` (`[WK5]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`WK5Stmt d` is checked to be `type_of% (@wk_step5 d hd)` by `rfl` (`StmtCheck.lean`). -/
def WK5Stmt (d : ℕ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ (k m : ℕ), 1 ≤ m →
          ∀ v ∈ setA G P, ∀ i : Fin P.length, (P.get i = v ∨ G.Adj (P.get i) v) →
            killTail G d ((1 / 2 : ℝ) ^ k) (setA G P) m v ≤
              Real.exp (-2) + C₁ / m + C₂ * wkW G d P i (2 ^ k)

/-- Prop form of the frozen node `wk_lemma1` (`[WKL]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`WKLStmt d` is checked to be `type_of% (@wk_lemma1 d hd)` by `rfl` (`StmtCheck.lean`). -/
def WKLStmt (d : ℕ) : Prop :=
  ∃ K₀ CΘ : ℝ, 1 ≤ K₀ ∧ 0 ≤ CΘ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
          thetaDy G d K (setA G P) ≤ CΘ * costT2 G d P

/-- Prop form of the frozen node `q5_lp` (`[Q5L]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q5LStmt d` is checked to be `type_of% (@q5_lp d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q5LStmt (d : ℕ) : Prop :=
  ∀ (s : ℝ) (hs : 1 < s),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
          ∑ x, maxFn G d f x ^ s ≤ C * ∑ x, f x ^ s

/-- Prop form of the frozen node `q5_poly` (`[Q5P]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q5PStmt d` is checked to be `type_of% (@q5_poly d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q5PStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      Summable (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) ∧
        ∑' j : ℕ, (qPoly d j z - z ^ mIdx d j) ^ 2 ≤ C * (1 - z)

/-- Prop form of the frozen node `q5_square` (`[Q5S]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q5SStmt d` is checked to be `type_of% (@q5_square d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q5SStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ,
          (∀ x, Summable (fun j : ℕ =>
            (((nbMat G d j - SCGen.holdP0 G d ^ mIdx d j) *ᵥ f) x) ^ 2)) ∧
          ∑ x, errFn G d f x ^ 2 ≤ C * SCGen.energyP0 G d f

/-- Prop form of the frozen node `q5_dom` (`[Q5D]`), the part after `{d : ℕ} (hd : 2 ≤ d)`;
`Q5DStmt d` is checked to be `type_of% (@q5_dom d hd)` by `rfl` (`StmtCheck.lean`). -/
def Q5DStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) → ∀ (j : ℕ) (x : V),
          ∑ y, greenLen G d j x y * f y ≤ C * (maxFn G d f x + errFn G d f x)

end SCTransport
end CritFPTAS
