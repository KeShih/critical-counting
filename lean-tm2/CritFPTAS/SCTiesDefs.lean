import CritFPTAS.SCCubeDefsTies
import CritFPTAS.sncubeFinal
import CritFPTAS.Probe2A2Arrows
import CritFPTAS.Probe2A2Diag
import CritFPTAS.Probe2A2Classify
import CritFPTAS.SCPhi2Place
import CritFPTAS.SCPhi3Valid
import CritFPTAS.WordsRate
import CritFPTAS.SCGeomClass
import CritFPTAS.SCGeomCompose
import CritFPTAS.SCGeomCount
import CritFPTAS.SCWordsCount
import CritFPTAS.SCStopsDefs
import Mathlib.Data.Fintype.Quotient

/-!
# SC-TIES: definitions, upstream interfaces, and target statements (`SCTiesDefs`, sorry-free)

Obligation `scties` = DAG node `SC-TIES` (`proof/ties.md:1–74`, `CORRECTED-DAG.md` row `SC-TIES`).
Design report: `formalization/reports/SCTIES-design.md`. This module is sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCTies

open Finset
open CritFPTAS.SCCube
open CritFPTAS.Probe2A2

/-! ## §0. Verbatim frozen upstream interfaces (LOCAL_WORKFLOW §4c) -/

/-- Frozen upstream `SC.Words.w3_count_forall` (`frozen/scwords/SCWordsNodes.lean`, sha256 `07b03cca…`). -/
def IfW3CountForall (d g c₁ : ℕ) : Prop :=
  2 ≤ d → 2 ≤ g →
  ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k l : ℕ,
    ((SC.Words.descSet (d := d) g c₁ k l).Finite ∧
      ((SC.Words.descSet (d := d) g c₁ k l).ncard : ℝ) ≤
        (K / η ^ 5) ^ (1 + k) * Real.exp (η * l)) ∧
    ((SC.Words.attSet (d := d) g c₁ k l).Finite ∧
      ((SC.Words.attSet (d := d) g c₁ k l).ncard : ℝ) ≤
        (K / η ^ 5) ^ (1 + k) * Real.exp (η * l))

/-- Frozen upstream `SC.Words.w3_forall` (`frozen/scwords/SCWordsNodes.lean`, sha256 `07b03cca…`). -/
def IfW3Forall (d g c₁ : ℕ) : Prop :=
  2 ≤ d → 2 ≤ g →
  ∃ K : ℝ, 1 ≤ K ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k l : ℕ,
      ((SC.Words.descSet (d := d) g c₁ k l).Finite ∧
        ((SC.Words.descSet (d := d) g c₁ k l).ncard : ℝ) ≤
          (K / η ^ 5) ^ (1 + k) * Real.exp (η * l)) ∧
      ((SC.Words.attSet (d := d) g c₁ k l).Finite ∧
        ((SC.Words.attSet (d := d) g c₁ k l).ncard : ℝ) ≤
          (K / η ^ 5) ^ (1 + k) * Real.exp (η * l))) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun →
      ∀ k l : ℕ,
      (∀ (cf : SC.Phi.WWord d → ℝ),
        (∀ D ∈ SC.Words.descSet (d := d) g c₁ k l,
          |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (SC.Phi.WWord d), (↑F : Set (SC.Phi.WWord d)) ⊆ SC.Words.descSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) ∧
      (∀ (cf : SC.Phi.Rec d → ℝ),
        (∀ D ∈ SC.Words.attSet (d := d) g c₁ k l,
          |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (SC.Phi.Rec d), (↑F : Set (SC.Phi.Rec d)) ⊆ SC.Words.attSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)))

/-! ## §1. Lemma E′: intra-word arrows are stretch hits at depth 0 (`cover.md:32,60–62`, `geometry.md:93`) -/

/-- Arrival-depth-0 convention for stretch hits (`geometry.md:34,93`, `cover.md:60`). -/
def StretchDepthZero {Row Word SetId : Type*} (A : ArrowData Row Word SetId)
    (depth : Row → ℝ) : Prop :=
  ∀ a w b, A.out a = .demand (.stretch w) b → depth a = 0

/-- Target shape for Lemma E′ on abstract `ArrowData` (`cover.md:32,60–62`, `geometry.md:93`). -/
def LemmaEPrimeStmt : Prop :=
  ∀ {Row Word SetId : Type} (A : ArrowData Row Word SetId), A.Conv →
    (∀ {a b : Row}, A.word a = A.word b → A.edge a b →
      A.out a = .demand (.stretch (A.word b)) b ∧ b = A.carrier (A.word b)) ∧
    (∀ (depth : Row → ℝ), StretchDepthZero A depth →
      ∀ {a b : Row}, A.word a = A.word b → A.edge a b → depth a = 0) ∧
    (∀ {a b : Row}, A.word a = A.word b → A.out a ≠ .matrix b)

/-- Target shape for Lemma E′ on D6 v2/v3 `arrowView` (`SCPhi2Place.lean:279`, `SCPhi3Valid.lean:155`). -/
def LemmaEPrimePhiStmt (d : ℕ) : Prop :=
  ∀ (rs : List (SC.Phi.RowX d)), (rs.map (·.rid)).Nodup → SC.Phi.ConvRows rs →
    ∀ {a b : ℕ ⊕ ℕ}, (SC.Phi.arrowView rs).word a = (SC.Phi.arrowView rs).word b →
      (SC.Phi.arrowView rs).edge a b →
        (SC.Phi.arrowView rs).out a = .demand (.stretch ((SC.Phi.arrowView rs).word b)) b ∧
        b = (SC.Phi.arrowView rs).carrier ((SC.Phi.arrowView rs).word b)

/-! ## §2. Functional-graph lemma SHAPE (`ties.md:3,56`, `cover.md:10–13,50`, `geometry.md:60`) -/

section FuncGraph

variable {Row Word SetId : Type*}

/-- Partial out-neighbor map of `ArrowData` (`cover.md:10–13`: out-degree ≤ 1). -/
def arrowSucc (A : ArrowData Row Word SetId) (r : Row) : Option Row :=
  match A.out r with
  | .demand _ r' => some r'
  | .matrix r' => some r'
  | .none => none
  | .wall => none

/-- `A.edge a b` iff `arrowSucc A a = some b` (`cover.md:10–13`). -/
theorem edge_iff_succ (A : ArrowData Row Word SetId) (a b : Row) :
    A.edge a b ↔ arrowSucc A a = some b := by
  unfold ArrowData.edge arrowSucc
  cases A.out a <;> simp

/-- Out-degree is at most one (`cover.md:10–13`). -/
theorem edge_unique (A : ArrowData Row Word SetId) {a b₁ b₂ : Row}
    (h1 : A.edge a b₁) (h2 : A.edge a b₂) : b₁ = b₂ := by
  rw [edge_iff_succ] at h1 h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Directed reachability along arrows (`ties.md:3`). -/
def Reaches (A : ArrowData Row Word SetId) : Row → Row → Prop :=
  Relation.ReflTransGen A.edge

/-- Positive-length directed cycle membership (`ties.md:3`). -/
def IsPeriodic (A : ArrowData Row Word SetId) (v : Row) : Prop :=
  Relation.TransGen A.edge v v

/-- Matrix-row permutation condition (`cover.md:13,50`): matrix arrows form bijections on matrix rows. -/
def MatPerm (A : ArrowData Row Word SetId) : Prop :=
  (∀ r r', A.out r = .matrix r' → ∃ r'', A.out r' = .matrix r'') ∧
  (∀ r₁ r₂ r', A.out r₁ = .matrix r' → A.out r₂ = .matrix r' → r₁ = r₂)

/-- Transitivity of weak connectivity `ArrowData.Conn` (`ties.md:3`). -/
theorem conn_trans (A : ArrowData Row Word SetId) {x y z : Row}
    (h1 : A.Conn x y) (h2 : A.Conn y z) : A.Conn x z := by
  induction h2 with
  | refl => exact h1
  | fwd _ he ih => exact .fwd ih he
  | bwd _ he ih => exact .bwd ih he

/-- Symmetry of weak connectivity `ArrowData.Conn` (`ties.md:3`). -/
theorem conn_symm (A : ArrowData Row Word SetId) {x y : Row} (h : A.Conn x y) : A.Conn y x := by
  induction h with
  | refl => exact .refl _
  | fwd _ he ih => exact conn_trans A (.bwd (.refl _) he) ih
  | bwd _ he ih => exact conn_trans A (.fwd (.refl _) he) ih

/-- Weak-connectivity setoid on rows (`ties.md:3`). -/
def connSetoid (A : ArrowData Row Word SetId) : Setoid Row where
  r := A.Conn
  iseqv := ⟨ArrowData.Conn.refl, fun h => conn_symm A h, fun h1 h2 => conn_trans A h1 h2⟩

/-- Weak components of the arrow graph (`ties.md:3`). -/
abbrev WeakComp (A : ArrowData Row Word SetId) := Quotient (connSetoid A)

/-- Directed reachability implies weak connectivity (`ties.md:3`). -/
theorem conn_of_reaches (A : ArrowData Row Word SetId) {x y : Row} (h : Reaches A x y) :
    A.Conn x y := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih => exact .fwd ih he

variable [Fintype Row] [DecidableEq Row]

noncomputable instance instDecidableEqWeakComp (A : ArrowData Row Word SetId) :
    DecidableEq (WeakComp A) :=
  Classical.decEq _

noncomputable instance instFintypeWeakComp (A : ArrowData Row Word SetId) :
    Fintype (WeakComp A) :=
  @Quotient.fintype _ _ (connSetoid A) (Classical.decRel _)

open Classical in
/-- Row set of a weak component (`ties.md:3`). -/
noncomputable def compRows (A : ArrowData Row Word SetId) (c : WeakComp A) : Finset Row :=
  univ.filter (fun r => Quotient.mk (connSetoid A) r = c)

theorem mem_compRows (A : ArrowData Row Word SetId) {c : WeakComp A} {r : Row} :
    r ∈ compRows A c ↔ Quotient.mk (connSetoid A) r = c := by
  classical simp [compRows]

theorem compRows_nonempty (A : ArrowData Row Word SetId) (c : WeakComp A) :
    (compRows A c).Nonempty := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep c
  exact ⟨r, (mem_compRows A).mpr rfl⟩

theorem compRows_conn (A : ArrowData Row Word SetId) (c : WeakComp A) {r r' : Row}
    (hr : r ∈ compRows A c) (hr' : r' ∈ compRows A c) : A.Conn r r' := by
  have h1 := (mem_compRows A).mp hr
  have h2 := (mem_compRows A).mp hr'
  exact Quotient.exact (h1.trans h2.symm)

theorem compRows_closed (A : ArrowData Row Word SetId) (c : WeakComp A) {r r' : Row}
    (hr : r ∈ compRows A c) (he : A.edge r r') : r' ∈ compRows A c := by
  rw [mem_compRows] at hr ⊢
  rw [← hr]
  exact Quotient.sound (conn_symm A (.fwd (.refl r) he))

theorem compRows_disjoint (A : ArrowData Row Word SetId) {c₁ c₂ : WeakComp A} (h : c₁ ≠ c₂) :
    Disjoint (compRows A c₁) (compRows A c₂) := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  exact h (((mem_compRows A).mp h1).symm.trans ((mem_compRows A).mp h2))

open Classical in
/-- Sinks (`arrowSucc A r = none`) in a weak component (`cover.md:10–11,22`). -/
noncomputable def compSinks (A : ArrowData Row Word SetId) (c : WeakComp A) : Finset Row :=
  (compRows A c).filter (fun r => arrowSucc A r = none)

open Classical in
/-- Periodic rows in a weak component (`ties.md:3`, `geometry.md:60`). -/
noncomputable def compPer (A : ArrowData Row Word SetId) (c : WeakComp A) : Finset Row :=
  (compRows A c).filter (fun r => IsPeriodic A r)

open Classical in
/-- Canonical `Probe2A2.Shape` derived from the arrow graph (`ties.md:3`, `A2-VERDICT` P-2). -/
noncomputable def compShape (A : ArrowData Row Word SetId) (c : WeakComp A) : Shape Row :=
  if hS : (compSinks A c).Nonempty then
    let s := hS.choose
    match A.out s with
    | .none => .forecast s (decide (∃ u : Row, A.edge u s))
    | _ => .fixed
  else
    let P := compPer A c
    if h1 : P.card = 1 then
      .loop (Finset.card_eq_one.mp h1).choose
    else if h2 : P.card = 2 then
      let hp := Finset.card_eq_two.mp h2
      .two hp.choose hp.choose_spec.choose
    else
      .long

/-- Structural properties of `compShape A` proved by the functional-graph lemma (`ties.md:3,56`). -/
structure ShapeFacts (A : ArrowData Row Word SetId) : Prop where
  root_mem : ∀ c r h, compShape A c = .forecast r h → r ∈ compRows A c
  unhit_rows : ∀ c r, compShape A c = .forecast r false → compRows A c ⊆ {r}
  hit_root_reach : ∀ c r, compShape A c = .forecast r true →
    A.out r = .none ∧ (∃ u ∈ compRows A c, A.edge u r) ∧
      (∀ x ∈ compRows A c, Reaches A x r) ∧ compPer A c = ∅
  fixed_sink : ∀ c, compShape A c = .fixed →
    ∃ s ∈ compRows A c, A.out s = .wall ∧ (∀ x ∈ compRows A c, Reaches A x s) ∧ compPer A c = ∅
  loop_cycle : ∀ c v, compShape A c = .loop v →
    v ∈ compRows A c ∧ A.edge v v ∧ compPer A c = {v} ∧ ∀ x ∈ compRows A c, Reaches A x v
  two_edges : ∀ c v₁ v₂, compShape A c = .two v₁ v₂ → A.edge v₁ v₂ ∧ A.edge v₂ v₁
  two_cycle : ∀ c v₁ v₂, compShape A c = .two v₁ v₂ →
    v₁ ∈ compRows A c ∧ v₂ ∈ compRows A c ∧ v₁ ≠ v₂ ∧ compPer A c = {v₁, v₂} ∧
      ∀ x ∈ compRows A c, Reaches A x v₁
  long_cycle : ∀ c, compShape A c = .long →
    ∃ (n : ℕ) (cyc : Fin (n + 3) ↪ Row),
      univ.map cyc = compPer A c ∧
      (∀ k, A.edge (cyc k) (cyc (finRotate (n + 3) k))) ∧
      ∀ x ∈ compRows A c, ∃ k, Reaches A x (cyc k)
  short_branch : ∀ c u,
    ((∃ v, compShape A c = .loop v) ∨ (∃ v₁ v₂, compShape A c = .two v₁ v₂)) →
    u ∈ compRows A c → u ∉ (compShape A c).cycRows →
    ∃ (R w : Row) (Br : Finset Row),
      R ∈ (compShape A c).cycRows ∧ w ∈ Br ∧ u ∈ Br ∧
      Br ⊆ compRows A c \ (compShape A c).cycRows ∧ A.edge w R ∧
      ∀ x ∈ Br, x ≠ w → ∃ y ∈ Br, A.edge x y

/-- Construct `Probe2A2.CompSys` from raw `ArrowData` and `ShapeFacts` (`A2-VERDICT` P-2). -/
noncomputable def compSysOf {Name : Type*} (A : ArrowData Row Word SetId)
    (N : NameData Name Word) (nm : Row → Option Name)
    (hword : ∀ r i, nm r = some i → A.word r = N.nWord i)
    (hcopy : ∀ r i, nm r = some i → A.copy r = N.nCopy i)
    (w : WeakComp A → ℝ) (hw : ∀ c, 0 ≤ w c) (hsh : ShapeFacts A) :
    CompSys Name Row Word SetId (WeakComp A) where
  A := A
  N := N
  nm := nm
  nm_word := hword
  nm_copy := hcopy
  shape := compShape A
  rows := compRows A
  w := w
  w_nonneg := hw
  root_mem := hsh.root_mem
  unhit_rows := hsh.unhit_rows
  two_edges := hsh.two_edges
  rows_conn := fun c r hr r' hr' => compRows_conn A c hr hr'

/-- Target shape for the functional-graph lemma (`ties.md:3,56`, `A2-VERDICT` P-2). -/
def ShapeStmt : Prop :=
  ∀ {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId), ShapeFacts A

/-- Sink-component structure (`ties.md:3`, `cover.md:10–11,22`): unique sink, reachability, no cycles. -/
def ReachesSinkStmt : Prop :=
  ∀ {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId) (c : WeakComp A) {s : Row}, s ∈ compSinks A c →
    (∀ s' ∈ compSinks A c, s' = s) ∧
    (∀ x ∈ compRows A c, Reaches A x s) ∧
    compPer A c = ∅ ∧
    ((¬ ∃ u : Row, A.edge u s) → compRows A c ⊆ {s})

/-- Sink-free component structure (`ties.md:3`, `geometry.md:60`): unique directed cycle and reachability. -/
def FuncCompCycleStmt : Prop :=
  ∀ {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId) (c : WeakComp A), compSinks A c = ∅ →
    (compPer A c).Nonempty ∧
    (∀ x ∈ compRows A c, ∃ v ∈ compPer A c, Reaches A x v) ∧
    (∀ v ∈ compPer A c, ∀ u ∈ compPer A c, Reaches A v u) ∧
    (∃ (p : ℕ) (hp : 1 ≤ p) (cyc : Fin p ↪ Row),
      univ.map cyc = compPer A c ∧ ∀ k : Fin p, A.edge (cyc k) (cyc (finRotate p k)))

/-- Off-cycle branch decomposition on a sink-free component (`geometry.md:101`, `ties.md:56`). -/
def FuncCompBranchStmt : Prop :=
  ∀ {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId) (c : WeakComp A),
    compSinks A c = ∅ →
    (∀ x ∈ compRows A c, ∃ v ∈ compPer A c, Reaches A x v) →
    ∀ u ∈ compRows A c, u ∉ compPer A c →
      ∃ (R w : Row) (Br : Finset Row),
        R ∈ compPer A c ∧ w ∈ Br ∧ u ∈ Br ∧
        Br ⊆ compRows A c \ compPer A c ∧ A.edge w R ∧
        ∀ x ∈ Br, x ≠ w → ∃ y ∈ Br, A.edge x y

/-- Target shape for matrix-cycle consequences (`cover.md:13,28,50`, `geometry.md:60`). -/
def MatCyclesStmt : Prop :=
  ∀ {Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId), MatPerm A →
    (∀ r r', A.out r = .matrix r' → IsPeriodic A r) ∧
    (∀ r r', A.out r = .matrix r' → ∀ x, Reaches A r x → ∃ y, A.out x = .matrix y) ∧
    (∀ r, ¬ IsPeriodic A r → arrowSucc A r ≠ none → ∃ t r', A.out r = .demand t r') ∧
    (A.C4 → ∀ r, A.out r ≠ .matrix r)

end FuncGraph

/-! ## §3. Word-role Cauchy–Schwarz, A2.3 span-rate budget, and preceding strings (`ties.md:43–49`) -/

/-- Positive integer compositions of `j` (lists of gaps `g ≥ 1` summing to `j`; `ties.md:49`). -/
def posComps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j + 1 => (Finset.range (j + 1)).biUnion fun m => (posComps (j - m)).image ((m + 1) :: ·)
termination_by j => j
decreasing_by omega

/-- Abstract O/P word-role tilted sum target (`ties.md:43–48`, `A2-VERDICT` §1.4, `PARAMS-SC` 7a). -/
def WordRoleAbstractStmt : Prop :=
  ∀ (Cη K₀ θ : ℝ) (C₀ : ℕ) (η R : ℝ),
    1 ≤ Cη → 0 ≤ K₀ → 0 < θ → θ < 1 → 0 < η → 0 ≤ R →
    (η + R < (1 / 2) * Real.log (1 / θ) →
      ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        ∀ {α : Type} [DecidableEq α] (F : Finset α) (deg len span : α → ℕ) (cf : α → ℝ),
          (∀ D ∈ F, 1 ≤ deg D) →
          (∀ D ∈ F, span D ≤ C₀ * deg D + len D) →
          (∀ k l : ℕ, ((F.filter (fun D => deg D = k ∧ len D = l)).card : ℝ) ≤
            Cη ^ (1 + k) * Real.exp (η * l)) →
          (∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l), |cf D| ≤
            Cη ^ (1 + k) * Real.exp (η * l) * (K₀ ^ k * θ ^ l)) →
          ∑ D ∈ F, Real.exp (R * (span D : ℝ)) * Real.sqrt (t ^ deg D * |cf D|) ≤ δ) ∧
    (η + R < Real.log (1 / θ) →
      ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        ∀ {α : Type} [DecidableEq α] (F : Finset α) (deg len span : α → ℕ) (cf : α → ℝ),
          (∀ D ∈ F, 1 ≤ deg D) →
          (∀ D ∈ F, span D ≤ C₀ * deg D + len D) →
          (∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l), |cf D| ≤
            Cη ^ (1 + k) * Real.exp (η * l) * (K₀ ^ k * θ ^ l)) →
          ∑ D ∈ F, Real.exp (R * (span D : ℝ)) * (t ^ deg D * |cf D|) ≤ δ)

/-- Concrete word-role sum on `SC.Words.descSet` consuming frozen `IfW3Forall` (`ties.md:43–48`). -/
def WordRoleSumStmt (d g c₁ : ℕ) : Prop :=
  2 ≤ d → 2 ≤ g →
  ∀ (η Ko Kst Krun R : ℝ), 0 < η → η ≤ 1 → 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun → 0 ≤ R →
    (η + R < (1 / 2) * Real.log (1 / thetaW d) →
      ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        ∀ (F : Finset (SC.Phi.WWord d)) (cf : SC.Phi.WWord d → ℝ),
          (∀ D ∈ F, 1 ≤ D.deg ∧ D ∈ SC.Words.descSet (d := d) g c₁ D.deg D.l) →
          (∀ k l, ∀ D ∈ SC.Words.descSet (d := d) g c₁ k l,
            |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
          ∑ D ∈ F, Real.exp (R * (D.span : ℝ)) * Real.sqrt (t ^ D.deg * |cf D|) ≤ δ) ∧
    (η + R < Real.log (1 / thetaW d) →
      ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        ∀ (F : Finset (SC.Phi.WWord d)) (cf : SC.Phi.WWord d → ℝ),
          (∀ D ∈ F, 1 ≤ D.deg ∧ D ∈ SC.Words.descSet (d := d) g c₁ D.deg D.l) →
          (∀ k l, ∀ D ∈ SC.Words.descSet (d := d) g c₁ k l,
            |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
          ∑ D ∈ F, Real.exp (R * (D.span : ℝ)) * (t ^ D.deg * |cf D|) ≤ δ)

/-- Preceding-string price target (`ties.md:48–49`, `combination.md:45`). -/
def PrecedingStringStmt : Prop :=
  ∀ (c c' q : ℝ), 0 < c' → c' < c → 0 ≤ q →
    q * Real.exp (-(c - c')) / (1 - Real.exp (-(c - c'))) ≤ 1 →
    (∀ j : ℕ, ∑ gs ∈ posComps j, q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
      Real.exp (-(c' * (j : ℝ)))) ∧
    (∀ j : ℕ, 1 ≤ j → ∑ gs ∈ posComps j, q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
      (q * Real.exp (-(c - c')) / (1 - Real.exp (-(c - c')))) * Real.exp (-(c' * (j : ℝ))))

/-! ## §4. Class-1 H58, Class-2 HM3, and Class-1 H60 (`ties.md:50–60`) -/

/-- Per-shape receiving-root Cauchy–Schwarz bound (`ties.md:58`). -/
def RootHitShapeStmt : Prop :=
  ∀ {Child P : Type} [DecidableEq Child] [Fintype P]
    (Ch : Finset Child) (c₀ : Child) (hc₀ : c₀ ∈ Ch)
    (W : P → ℝ) (inc : Child → P → ℝ) (Sup : Child → ℝ) (L1₀ Z BW : ℝ),
    (∀ p, 0 ≤ W p) → (∀ c ∈ Ch, ∀ p, 0 ≤ inc c p) → (∀ c ∈ Ch, 0 ≤ Sup c) →
    0 ≤ L1₀ → 0 ≤ Z → 0 ≤ BW →
    (∀ c ∈ Ch, ∀ p, inc c p ≤ Sup c) →
    (∑ p, inc c₀ p ≤ L1₀ * Z) →
    (∑ p, W p ^ 2 ≤ BW) →
    ∑ p, W p * (∏ c ∈ Ch, inc c p) ≤
      (∏ c ∈ Ch.erase c₀, Sup c) * Real.sqrt (Sup c₀ * L1₀ * Z * BW)

/-- Target shape for `HM3` (unhit ordinary forecast class-2 norm from `(M3b)`; `ties.md:52,58`). -/
def HM3Stmt : Prop :=
  ∀ {Name Row Word SetId Comp Shp P K : Type}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    [Fintype Shp] [DecidableEq Shp] [Fintype P] [Fintype K]
    (S : CompSys Name Row Word SetId Comp) (shp : Comp → Shp) (fam : Shp → K) (spanK : K → ℕ)
    (Wfam : P → K → ℝ) (pos : Shp → Name → Option P)
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (act : Shp → ℝ) (hact : ∀ σ, 0 ≤ act σ)
    (ε' CM3 E : ℝ) (hCM3 : 0 ≤ CM3) (hE : 0 ≤ E)
    (hM3 : ∑ p, ∑ k, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 ≤ CM3 * E)
    (henc : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .unhitOrd ∧ i ∈ S.names c) ∧ shp c = σ),
      S.w c ≤ act σ * SCGen.embed (pos σ) (fun p => Wfam p (fam σ)) i),
    ∑ i, S.gT .unhitOrd i ^ 2 ≤
      (∑ σ, act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2)) ^ 2 * (CM3 * E)

/-- Target shape for `H58` (receiving scalar forecast root class-1 mass; `ties.md:58`). -/
def H58Stmt : Prop :=
  ∀ {Name Row Word SetId Comp Shp Child P K : Type}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    [Fintype Shp] [DecidableEq Shp] [DecidableEq Child] [Fintype P] [Fintype K]
    (S : CompSys Name Row Word SetId Comp) (shp : Comp → Shp) (kσ : Shp → ℕ)
    (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c))
    (fam : Shp → K) (spanK : K → ℕ) (Wfam : P → K → ℝ)
    (hW0 : ∀ p k, 0 ≤ Wfam p k)
    (Ch : Shp → Finset Child) (c₀ : Shp → Child) (hc₀ : ∀ σ, c₀ σ ∈ Ch σ)
    (inc : Shp → Child → P → ℝ) (Sup : Shp → Child → ℝ) (L1₀ act : Shp → ℝ)
    (hinc0 : ∀ σ, ∀ c ∈ Ch σ, ∀ p, 0 ≤ inc σ c p)
    (hSup0 : ∀ σ, ∀ c ∈ Ch σ, 0 ≤ Sup σ c)
    (hL10 : ∀ σ, 0 ≤ L1₀ σ) (hact0 : ∀ σ, 0 ≤ act σ)
    (hSup : ∀ σ, ∀ c ∈ Ch σ, ∀ p, inc σ c p ≤ Sup σ c)
    (ε' Z CM3 E : ℝ) (hZ : 0 ≤ Z) (hCM3 : 0 ≤ CM3) (hE : 0 ≤ E)
    (hL1 : ∀ σ, ∑ p, inc σ (c₀ σ) p ≤ L1₀ σ * Z)
    (hM3 : Z + ∑ p, ∑ k, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 ≤ CM3 * E)
    (henc : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .rootHit ∧ shp c = σ), S.w c ≤
      act σ * ∑ p, Wfam p (fam σ) * (∏ c ∈ Ch σ, inc σ c p)),
    S.mass1 .rootHit ≤
      (∑ σ, tieCstar ^ kσ σ * act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) *
        (∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ)) * (CM3 * E)

/-- Target shape for `H60` (fixed external receivers class-1 bound and budget shift; `ties.md:60`). -/
def H60Stmt : Prop :=
  (∀ {Name Row Word SetId Comp EIdx Shp : Type}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    [DecidableEq EIdx] [Fintype Shp] [DecidableEq Shp]
    (S : CompSys Name Row Word SetId Comp) (Ext : Finset EIdx)
    (extOf : Comp → Option EIdx) (shp : Comp → Shp) (kσ Mσ : Shp → ℕ)
    (hk : ∀ σ, 1 ≤ kσ σ)
    (hExt : ∀ c, S.ctype c = .fixedRecv → ∃ x ∈ Ext, extOf c = some x)
    (hrows : ∀ c, S.ctype c = .fixedRecv → (S.rows c).card ≤ kσ (shp c))
    (N q ε κ : ℝ), 0 ≤ N → 0 ≤ q → N * q ≤ 1 / 2 → 0 ≤ ε → ε < κ →
    (∀ a b : ℕ, ((univ.filter (fun σ : Shp => kσ σ = a ∧ Mσ σ = b)).card : ℝ) ≤
      N ^ a * Real.exp (ε * b)) →
    (∀ x ∈ Ext, ∀ σ : Shp,
      ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x ∧ shp c = σ),
        S.w c * tieCstar ^ kσ σ ≤ q ^ kσ σ * Real.exp (-(κ * (Mσ σ : ℝ)))) →
    S.mass1 .fixedRecv ≤ (2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹) * (Ext.card : ℝ)) ∧
  (∀ {Name Comp : Type} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    (D : TieData Name Comp) (a E b60 : ℝ), 0 < a → a ≤ 1 / 2 → 1 ≤ E → 0 ≤ b60 →
    D.class1Mass ≤ a * E + b60 →
    ∑ i, D.gVec i ^ 2 ≤ a ^ 2 * E →
    (∀ x y : Name → ℝ, ∑ i, ∑ j, x i * D.Kmat i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) →
    ∑ i, ∑ j, D.Kmat i j ^ 2 ≤ a ^ 2 * E →
    (∀ i, D.Kmat i (D.J i) = 0) →
    ∀ F : Finset Name, D.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E + 4 * b60))

/-- Nonnegativity of `SCStops.Sys.Wfam` (`stops.md:91`). -/
theorem stops_Wfam_nonneg {Ω ι Λ Y Ex P K : Type} [Fintype ι] [DecidableEq P] [DecidableEq K]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (d : ℕ) {Kw Cb : ℝ} (hKw : 0 ≤ Kw) (hCb : 0 ≤ Cb)
    (δW : ℝ) (p : P) (k : K) (σ : Ω) :
    0 ≤ X.Wfam d Kw Cb δW p k σ := by
  unfold SCStops.Sys.Wfam SCStops.Sys.Wpr
  refine sum_nonneg fun i _ => ?_
  have hsum : 0 ≤ ∑ r ∈ range (X.R i), Real.exp (δW * (r : ℝ)) * (|X.An i r σ| + |X.En i r σ|) :=
    sum_nonneg fun r _ => by positivity
  positivity

/-- Lower bound `Z ≤ SCStops.Sys.EU` (`stops.md:91–96`). -/
theorem stops_EU_ge_Z {Ω ι Λ Y Ex P K : Type} [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ)
    (hYb : 0 ≤ Yb) (σ : Ω) :
    Z ≤ X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  unfold SCStops.Sys.EU SCStops.Sys.n17score
  have hTsq : ∀ i g, 0 ≤ X.Tsq κU i g σ := fun i g => by
    unfold SCStops.Sys.Tsq SCStops.Sys.supE
    refine sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le ?_
    exact Real.iSup_nonneg fun e => sq_nonneg _
  have h1 : 0 ≤ ∑ i, Real.exp (-(δ' * (X.spanK (X.win i) : ℝ))) *
      (X.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X.gaps i, X.Tsq κU i g σ + X.bstar i ^ 2 +
        X.extra i ^ 2) :=
    sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (by
      have hgap : 0 ≤ ∑ g ∈ X.gaps i, X.Tsq κU i g σ := sum_nonneg fun g _ => hTsq i g
      nlinarith [sq_nonneg (X.dsc CB M Nst β κ κ₁ i σ), sq_nonneg (X.bstar i), sq_nonneg (X.extra i)])
  have h2 : 0 ≤ ∑ i, Real.exp (-(ε' * (X.mW i : ℝ))) *
      (X.Bn d i σ ^ 2 + X.Jn d i σ ^ 2 +
        ∑ r ∈ range (X.R i), Real.exp (κ'' * (r : ℝ)) * (X.An i r σ ^ 2 + |X.En i r σ|)) :=
    sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (by
      have h3 : 0 ≤ ∑ r ∈ range (X.R i), Real.exp (κ'' * (r : ℝ)) * (X.An i r σ ^ 2 + |X.En i r σ|) :=
        sum_nonneg fun r _ => by positivity
      nlinarith [sq_nonneg (X.Bn d i σ), sq_nonneg (X.Jn d i σ)])
  linarith

/-! ## §5. Two-copy factorization (`ties.md:7,73`, `combination.md:103`; port of `Probe2A2Copies`) -/

section TwoCopyDefs

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp) (cp : Name → Bool) (ccp : Comp → Bool) (isP : Name → Prop)

/-- Every name of a component lies in the component's copy (`combination.md:103`). -/
def CopyLocal : Prop := ∀ c, ∀ i ∈ D.names c, cp i = ccp c

/-- `O` ties stay in one copy and `P` ties cross to a `P` name in the other copy (`ties.md:7,73`). -/
def JCopy : Prop :=
  ∀ i, (¬ isP i → cp (D.J i) = cp i) ∧ (isP i → cp (D.J i) ≠ cp i ∧ isP (D.J i))

open Classical in
/-- Copy-`b` block of `K` (`ties.md:56,73`). -/
noncomputable def Kcopy (b : Bool) (i j : Name) : ℝ :=
  ∑ c ∈ univ.filter (fun c => ccp c = b ∧ D.cls c = .two ∧ i ∈ D.names c ∧
    j ∈ D.names c ∧ i ≠ j), D.w c

/-- Names carried by a selection of components (`ties.md:7`). -/
def selNames (Sel : Finset Comp) : Finset Name := Sel.biUnion D.names

/-- Single-copy admissibility for `O` ties (`ties.md:73`). -/
def AdmCopy (b : Bool) (Sel : Finset Comp) : Prop :=
  (∀ c ∈ Sel, ccp c = b) ∧
  (∀ c ∈ Sel, ∀ c' ∈ Sel, c ≠ c' → Disjoint (D.names c) (D.names c')) ∧
  (∀ i ∈ selNames D Sel, ¬ isP i → D.J i ∈ selNames D Sel)

open Classical in
/-- The `P` names carried by a selection (`ties.md:73`). -/
noncomputable def plist (Sel : Finset Comp) : Finset Name := (selNames D Sel).filter isP

open Classical in
/-- Copy-`false` positive total at `P` list `L` (`ties.md:73`, `combination.md:103`). -/
noncomputable def Xf (L : Finset Name) : ℝ :=
  ∑ S ∈ (univ : Finset Comp).powerset.filter
    (fun S => AdmCopy D ccp isP false S ∧ plist D isP S = L), ∏ c ∈ S, D.w c

open Classical in
/-- Copy-`true` positive total at `P` list `L` read through `J` (`ties.md:73`, `combination.md:103`). -/
noncomputable def Xt (L : Finset Name) : ℝ :=
  ∑ S ∈ (univ : Finset Comp).powerset.filter
    (fun S => AdmCopy D ccp isP true S ∧ (plist D isP S).image D.J = L), ∏ c ∈ S, D.w c

theorem Xf_nonneg (L : Finset Name) : 0 ≤ Xf D ccp isP L := by
  classical exact sum_nonneg fun _ _ => prod_nonneg fun c _ => D.w_nonneg c

theorem Xt_nonneg (L : Finset Name) : 0 ≤ Xt D ccp isP L := by
  classical exact sum_nonneg fun _ _ => prod_nonneg fun c _ => D.w_nonneg c

end TwoCopyDefs

open Classical in
/-- Copy of a component in `CompSys`: the copy of any of its rows (`combination.md:103`). -/
noncomputable def compCcp {Name Row Word SetId Comp : Type*}
    (S : CompSys Name Row Word SetId Comp) (c : Comp) : Bool :=
  if h : (S.rows c).Nonempty then S.A.copy h.choose else false

/-- `CopyEdge` implies `CopyLocal` for `CompSys` (`combination.md:103`). -/
theorem compSys_copyLocal {Name Row Word SetId Comp : Type*}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : CompSys Name Row Word SetId Comp) (hcopy : S.A.CopyEdge) :
    CopyLocal S.tieData S.N.nCopy (compCcp S) := by
  intro c i hi
  obtain ⟨r, hr, hri⟩ := S.mem_names.1 hi
  have hne : (S.rows c).Nonempty := ⟨r, hr⟩
  unfold compCcp
  rw [dif_pos hne, ← S.nm_copy r i hri]
  exact S.A.conn_same_copy hcopy (S.rows_conn c r hr _ hne.choose_spec)

/-- `CompSys` tie involution satisfies `JCopy` (`ties.md:7,73`). -/
theorem compSys_jCopy {Name Row Word SetId Comp : Type*}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : CompSys Name Row Word SetId Comp) :
    JCopy S.tieData S.N.nCopy S.N.isP :=
  fun i => ⟨fun h => (S.N.J_O i h).2, fun h => S.N.J_P i h⟩

/-- Two-copy block-diagonality and admissibility splitting statement (`ties.md:7,73`, `combination.md:103`). -/
def TwoCopyAdmStmt : Prop :=
  ∀ {Name Comp : Type} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    (D : TieData Name Comp) (cp : Name → Bool) (ccp : Comp → Bool) (isP : Name → Prop),
    CopyLocal D cp ccp → JCopy D cp isP →
    (∀ i j, cp i ≠ cp j → D.Kmat i j = 0) ∧
    (∀ i j, D.Kmat i j = Kcopy D ccp false i j + Kcopy D ccp true i j) ∧
    (∀ i, isP i → D.Kmat i (D.J i) = 0) ∧
    (∀ Sel : Finset Comp,
      D.Admissible ∅ Sel ↔
        AdmCopy D ccp isP false (Sel.filter (fun c => ccp c = false)) ∧
        AdmCopy D ccp isP true (Sel.filter (fun c => ccp c = true)) ∧
        plist D isP (Sel.filter (fun c => ccp c = false)) =
          (plist D isP (Sel.filter (fun c => ccp c = true))).image D.J)

/-- Two-copy sum factorization statement (`ties.md:73`, `combination.md:103`). -/
def TwoCopyTotalStmt : Prop :=
  ∀ {Name Comp : Type} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    (D : TieData Name Comp) (cp : Name → Bool) (ccp : Comp → Bool) (isP : Name → Prop),
    CopyLocal D cp ccp → JCopy D cp isP →
    D.total ∅ = ∑ L : Finset Name, Xf D ccp isP L * Xt D ccp isP L

/-! ## §6. Priority words and M4-COUNT (`ties.md:63–74`, `SCCubeDefsTies` consumer obligation) -/

/-- Consecutive nonempty ordered partition of `T` into blocks (`ties.md:67`). -/
def IsConsecPart {Tm : Type*} [LinearOrder Tm] (T : Finset Tm) (B : List (Finset Tm)) : Prop :=
  (∀ b ∈ B, b.Nonempty) ∧
  B.Pairwise (fun b₁ b₂ => ∀ x ∈ b₁, ∀ y ∈ b₂, x < y) ∧
  B.foldr (· ∪ ·) ∅ = T

open Classical in
/-- Set of minimum elements of the blocks in `B` (injective code in `T.powerset`; `ties.md:67`). -/
noncomputable def partStarts {Tm : Type*} [LinearOrder Tm] (B : List (Finset Tm)) : Finset Tm :=
  (B.filterMap fun b => if h : b.Nonempty then some (b.min' h) else none).toFinset

/-- Explicit weight base `D_ε` for `M4-COUNT` (`ties.md:67`). -/
noncomputable def m4WeightBase (ε Cε : ℝ) (Cm : ℕ) : ℝ :=
  max 1 (2 * Cε * (2 : ℝ) ^ Cm * (1 + Cε / (1 - Real.exp (-ε))))

/-- Factorized priority-list weight `w_L = D_ε^k e^{2εl}` (`ties.md:67,73`). -/
noncomputable def m4Weight (Dε ε : ℝ) (k l : ℕ) : ℝ :=
  Dε ^ k * Real.exp (2 * ε * (l : ℝ))

theorem m4WeightBase_ge_one (ε Cε : ℝ) (Cm : ℕ) : 1 ≤ m4WeightBase ε Cε Cm :=
  le_max_left _ _

theorem m4Weight_pos {Dε : ℝ} (hD : 0 < Dε) (ε : ℝ) (k l : ℕ) : 0 < m4Weight Dε ε k l := by
  unfold m4Weight; positivity

/-- `√(w_L)` factors into `(√D_ε)^k e^{εl}` (`ties.md:73`). -/
theorem sqrt_m4Weight_eq {Dε : ℝ} (hD : 0 ≤ Dε) (ε : ℝ) (k l : ℕ) :
    Real.sqrt (m4Weight Dε ε k l) = Real.sqrt Dε ^ k * Real.exp (ε * (l : ℝ)) := by
  unfold m4Weight
  rw [Real.sqrt_mul (pow_nonneg hD _)]
  have h1 : Real.sqrt (Dε ^ k) = Real.sqrt Dε ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg Dε) k), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hD]
  have h2 : Real.sqrt (Real.exp (2 * ε * (l : ℝ))) = Real.exp (ε * (l : ℝ)) := by
    rw [← Real.sqrt_sq (Real.exp_pos (ε * (l : ℝ))).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [h1, h2]

/-- Multiplicativity of `m4Weight` over a list of words (`ties.md:73`). -/
theorem m4Weight_sum (Dε ε : ℝ) (k₁ k₂ l₁ l₂ : ℕ) :
    m4Weight Dε ε (k₁ + k₂) (l₁ + l₂) = m4Weight Dε ε k₁ l₁ * m4Weight Dε ε k₂ l₂ := by
  unfold m4Weight
  rw [pow_add, Nat.cast_add, mul_add, Real.exp_add]
  ring

/-- Consecutive-partition cardinality bound and disjoint-span bridge (`ties.md:67`). -/
def ConsecPartCardStmt : Prop :=
  (∀ {Tm : Type} [LinearOrder Tm] [DecidableEq Tm] (T : Finset Tm)
      (B₁ B₂ : List (Finset Tm)),
      IsConsecPart T B₁ → IsConsecPart T B₂ → partStarts B₁ = partStarts B₂ → B₁ = B₂) ∧
  (∀ {Tm : Type} [LinearOrder Tm] [DecidableEq Tm] (T : Finset Tm)
      (F : Finset (List (Finset Tm))),
      (∀ B ∈ F, IsConsecPart T B) → F.card ≤ 2 ^ T.card) ∧
  (∀ (ws : List (Finset ℕ × ℕ × ℕ)),
      (∀ w ∈ ws, w.1.Nonempty ∧ ∀ x ∈ w.1, w.2.1 ≤ x ∧ x ≤ w.2.2) →
      ws.Pairwise (fun w₁ w₂ => w₁.2.2 < w₂.2.1) →
      IsConsecPart ((ws.map Prod.fst).foldr (· ∪ ·) ∅) (ws.map Prod.fst))

/-- Abstract `M4-COUNT` data: a finite family of lists of disjoint-span marked words (`ties.md:65–69`). -/
structure MarkedListSys (Tm Lst WordInst Desc : Type*) [LinearOrder Tm] where
  T : Lst → Finset Tm
  items : Lst → List WordInst
  wMarks : WordInst → Finset Tm
  wDesc : WordInst → Desc
  dDeg : Desc → ℕ
  dLen : Desc → ℕ
  hpart : ∀ L : Lst, IsConsecPart (T L) ((items L).map wMarks)
  huniq : Function.Injective items
  htrans : ∀ w₁ w₂ : WordInst, wDesc w₁ = wDesc w₂ → wMarks w₁ = wMarks w₂ → w₁ = w₂

namespace MarkedListSys

variable {Tm Lst WordInst Desc : Type*} [LinearOrder Tm]
variable (M : MarkedListSys Tm Lst WordInst Desc)

/-- Total marked input degree `k(L)` (`ties.md:67`). -/
def totDeg (L : Lst) : ℕ := ((M.items L).map (fun w => M.dDeg (M.wDesc w))).sum

/-- Total marked continuation length `l(L)` (`ties.md:67`). -/
def totLen (L : Lst) : ℕ := ((M.items L).map (fun w => M.dLen (M.wDesc w))).sum

end MarkedListSys

/-- Target shape for `M4-COUNT` (`ties.md:67–69`, `SCCubeDefsTies` consumer obligation). -/
def M4CountStmt : Prop :=
  ∀ (ε Cε : ℝ) (Cm : ℕ), 0 < ε → 1 ≤ Cε → 1 ≤ Cm →
    ∀ {Tm Lst WordInst Desc : Type} [LinearOrder Tm] [DecidableEq Tm]
      [Fintype Lst] [DecidableEq Lst] [DecidableEq Desc]
      (M : MarkedListSys Tm Lst WordInst Desc),
      (∀ L : Lst, ∀ w ∈ M.items L,
        1 ≤ M.dDeg (M.wDesc w) ∧ (M.wMarks w).card ≤ Cm * M.dDeg (M.wDesc w)) →
      (∀ (k l : ℕ) (F : Finset Desc),
        (∀ D ∈ F, (∃ L : Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ M.dDeg D = k ∧ M.dLen D = l) →
          (F.card : ℝ) ≤ Cε ^ (1 + k) * Real.exp (ε * (l : ℝ))) →
      ∀ T₀ : Finset Tm,
        ∑ L ∈ univ.filter (fun L => M.T L = T₀),
          (m4Weight (m4WeightBase ε Cε Cm) ε (M.totDeg L) (M.totLen L))⁻¹ ≤ 2

/-- Target shape for `(M4)` instantiated from frozen `SC-WORDS` (`ties.md:67–69`). -/
def M4OfW3Stmt (d g c₁ : ℕ) : Prop :=
  2 ≤ d → 2 ≤ g →
  ∀ (ε : ℝ) (Cm : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ Cm →
    ∃ Dε : ℝ, 1 ≤ Dε ∧
      ∀ {Tm Lst WordInst : Type} [Fintype Tm] [LinearOrder Tm] [DecidableEq Tm]
        [Fintype Lst] [DecidableEq Lst] {Ω : Tm → Type} [∀ t, Fintype (Ω t)]
        (μ : ∀ t, Ω t → ℝ) (hμ0 : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
        (M : MarkedListSys Tm Lst WordInst (SC.Phi.WWord d)),
        (∀ D, M.dDeg D = D.deg ∧ M.dLen D = D.l) →
        (∀ L : Lst, ∀ w ∈ M.items L,
          M.wDesc w ∈ SC.Words.descSet (d := d) g c₁ (M.wDesc w).deg (M.wDesc w).l ∧
          1 ≤ (M.wDesc w).deg ∧ (M.wMarks w).card ≤ Cm * (M.wDesc w).deg) →
        ∀ (f : Lst → ∀ t, Ω t → ℂ),
          (∀ L, ∀ t ∈ M.T L, ∑ x, (μ t x : ℂ) * f L t x = 0) →
          (∀ L t x, ‖f L t x‖ ≤ 1) →
          ∀ (c : Lst → ℂ),
            prodAvgR μ (fun ω => ‖∑ L, c L * chi (M.T L) (f L) ω‖ ^ 2) ≤
              2 * ∑ L, m4Weight Dε ε (M.totDeg L) (M.totLen L) * ‖c L‖ ^ 2

/-- Target shape for `(M4)` + two-copy factorization + `(M2)` (`ties.md:69–74`, `combination.md:103`). -/
def PrioritySquareM2Stmt (d g c₁ : ℕ) : Prop :=
  2 ≤ d → 2 ≤ g →
  ∀ (ε : ℝ) (Cm : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ Cm →
    ∃ Dε : ℝ, 1 ≤ Dε ∧
      ∀ {Tm Lst WordInst Name Comp : Type} [Fintype Tm] [LinearOrder Tm] [DecidableEq Tm]
        [Fintype Lst] [DecidableEq Lst] [Fintype Name] [DecidableEq Name]
        [Fintype Comp] [DecidableEq Comp] {Ω : Tm → Type} [∀ t, Fintype (Ω t)]
        (μ : ∀ t, Ω t → ℝ) (hμ0 : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
        (M : MarkedListSys Tm Lst WordInst (SC.Phi.WWord d)),
        (∀ D, M.dDeg D = D.deg ∧ M.dLen D = D.l) →
        (∀ L : Lst, ∀ w ∈ M.items L,
          M.wDesc w ∈ SC.Words.descSet (d := d) g c₁ (M.wDesc w).deg (M.wDesc w).l ∧
          1 ≤ (M.wDesc w).deg ∧ (M.wMarks w).card ≤ Cm * (M.wDesc w).deg) →
        ∀ (f : Lst → ∀ t, Ω t → ℂ),
          (∀ L, ∀ t ∈ M.T L, ∑ x, (μ t x : ℂ) * f L t x = 0) →
          (∀ L t x, ‖f L t x‖ ≤ 1) →
          ∀ (c : Lst → ℂ) (D : TieData Name Comp) (cp : Name → Bool) (ccp : Comp → Bool)
            (isP : Name → Prop),
            CopyLocal D cp ccp → JCopy D cp isP →
            ∀ (pnames : Lst → Finset Name), Function.Injective pnames →
            ∀ (Mext a E b60 : ℝ), 0 ≤ Mext → 0 < a → a ≤ 1 / 2 → 1 ≤ E → 0 ≤ b60 →
            (∀ L, Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖ ≤
              Mext * Xf D ccp isP (pnames L)) →
            (∀ L, Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖ ≤
              Mext * Xt D ccp isP (pnames L)) →
            D.class1Mass ≤ a * E + b60 →
            ∑ i, D.gVec i ^ 2 ≤ a ^ 2 * E →
            (∀ x y : Name → ℝ, ∑ i, ∑ j, x i * D.Kmat i j * y j ≤
              a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) →
            ∑ i, ∑ j, D.Kmat i j ^ 2 ≤ a ^ 2 * E →
            (∀ i, D.Kmat i (D.J i) = 0) →
            prodAvgR μ (fun ω => ‖∑ L, c L * chi (M.T L) (f L) ω‖ ^ 2) ≤
              2 * Mext ^ 2 * Real.exp (4 * a * E + 4 * b60)

/-- Non-vacuity witness statement (GAPS P16 rule 5; `ties.md:7–58`). -/
def TiesNonVacStmt : Prop :=
  ∃ (A : ArrowData (Fin 3 × Bool) (Fin 3) (Fin 3))
    (N : NameData (Fin 3 × Bool) (Fin 3))
    (hsh : ShapeFacts A)
    (S : CompSys (Fin 3 × Bool) (Fin 3 × Bool) (Fin 3) (Fin 3) (WeakComp A)),
    A.Conv ∧ A.CopyEdge ∧
    (∀ c, S.ctype c ≠ .optional) ∧
    (∀ i, S.tieData.Kmat i (S.tieData.J i) = 0) ∧
    S.tieData.Kmat (1, true) (2, true) = 1 / 100 ∧
    (∃ c, S.ctype c = .rootHit ∧ (S.names c).Nonempty ∧
      ∀ i ∈ S.names c, S.N.J i ∈ S.names c)

end CritFPTAS.SCTies
