import CritFPTAS.ConcreteCA1Defs
import CritFPTAS.SCLevelsFinal
import CritFPTAS.SCN10Final
import CritFPTAS.SCPositiveFinal
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.sngreenN_bare_path_mass

/-!
# SC-LEVELS F3a/F3b (`PerLevelN15` bridge and probabilistic `(N18)`): definitions and statement shapes (`SCLevelsN1518Defs`, sorry-free)

Design report `reports/LVN1518-design.md` (ID `lvn1518`). Covers the unowned inputs F3a
(`ConcreteD.PerLevelN15`, `ConcreteDDefs.lean:391`) and F3b (`ConcreteD4.PerLevelN18`,
`ConcreteD4Defs.lean:352`) at the D6 rows of `ConcreteCA1.famCA1` (`ConcreteCA1Defs.lean:58`), in the
exact form consumed by `ConcreteD4.RepSpec4` (`ConcreteD4Defs.lean:369`) and `ConcreteCA1.TgtRows`
(`ConcreteCA1Defs.lean:140`).

Sources: `proof/levels.md` §§4.2–4.3, 5, 5.1 (`levels.md:147–263`); `reports/SCLEVELS-design.md`;
`reports/simplify/probe3/LEVELS-VERDICT.md` §§1.3, 1.5, 1.7.

## Contents (sorry-free; definitions, elementary proved lemmas, and `Prop`-valued statement shapes)
* §1 Canonical `(N10)` constants `bN10`, `cN10`, `b1N11 := 8 * bN10 + 3`, `b2N13 := 8 * bN10 + 4`
  (extracted from root `SCN10.n10_exp`, `SCN10Final.lean:568`), and the backbone lemma `bbOf_isBackbone`
  (root `SCGreen.bare_path_mass_spec`).
* §2 Proximity graphs, connected components (`isConn`, `compOf`), marks (`isMark`, `markedSet`,
  `isRetained`, `isUnretained`, `markCount`), the functional `𝒟(u)` (`ValidColl`, `collVal`, `dFunc`),
  piecewise-linear cutoffs (`ramp`, `uPrime`, `uDPrime`), announcement posterior (`piAnn`), and
  independent Bernoulli law (`bernLaw`).
* §3 Candidate-label geometry (`LabGeom`, `LabGeom.Ok`), single-level label systems (`LabLevel`,
  `LabLevelOK`), multi-level records (`RecItem`, `recSet`, `recSz`, `recLev`, `recItemSz`), and the
  `TreeAt` predicate (fixed-`C2t` form of `SCLevels.TreeStmt`).
* §4 The CA-1 record interface (`RowRecAt`, `CA1SlotRowsIface`) at a general slot `S : ConcreteCA1.Slot d m`,
  and the named interface constants `ctRC`, `CmCpOK`, `C2tLV`, `SlotBoundStmt`, `deltaLV`, `N1LV` (review
  round v1). CA-1's obligations contain no (N11)–(N18) inequality and, since v1, no (N7)/(N8) `TreeAt`
  clause; they do contain the §4.3 label geometry inside `LabLevelOK` (listed below; it is NOT purely
  combinatorial: it needs (P4) and neighbour comparability, report §7).
* §5 The 11 node statement shapes (`N12AnnPostStmt`, `N11DDecompStmt`, `N11HerbstSepStmt`,
  `N11PieceTourStmt`, `N11TreeNormStmt`, `N11PieceTailStmt`, `N13WeightSumStmt`, `N14ProbStmt`,
  `N15LowBridgeStmt`, `N18FromN13Stmt`, `N15HighBridgeStmt`), the target statement shapes
  (`LVN11Stmt`, `LVN13Stmt`, `LVN14Stmt`, `LVN18Stmt`), and `OpenNodes` (the conjunction of the five
  open node statements, nodes 3, 4, 5, 6, 8).

## Named hypotheses (`LOCAL_WORKFLOW.md` §2.6)
* `OpenNodes d` (owner SC-LEVELS, nodes `n11_herbst_sep`, `n11_piece_tour`, `n11_tree_norm`,
  `n11_piece_tail`, `n14_prob`; OPEN): an explicit hypothesis of every target of `SCLevelsN1518.lean`.
* `CA1SlotRowsIface hd S` (owner CA-1, INTERFACE-PENDING), every clause:
  1. constants, quantified once before all instances: `rc₀ : RowCst`, `P : LabGeom`, `m_lab`, one `δ`,
     one `N₁`;
  2. `CmCpOK d rc₀` (`3 ≤ C₋, C₊`, `b₅/C₋ < c₁(ε=0)`, `b₅/C₊ < min(c₁, c₂(1))(ε=0)/2`);
     `IsPathCost d rc₀.Z₃`; `0 ≤ rc₀.mult`; `1 ≤ rc₀.co`; `1 ≤ m_lab`;
  3. `P.Ok (C2tLV d P.K P.ct P.C0 P.C1)` (`LabGeom.Ok`: ranges of `c_t, C₀, C₁`, `n_list, M_ctr, M_slab ≥ 1`,
     `c_*, c₀ > 0`, `C_* ≥ 1`, `C_cnt, b_cnt ≥ 0`, and the four §4.2–4.3 constant inequalities);
  4. `0 < δ ≤ deltaLV d rc₀ P m_lab` and `N1LV d rc₀ P m_lab δ ≤ N₁`;
  5. at every `InstOKA (famA hd S) 1 p x`, one rows map `rep` with `RepOK4`, `EnvDom4`, and `RowRecAt` at
     `(N₁, δ)`, `C2t = C2tLV …`, whose six clauses are: `hLabOK` = `LabLevelOK` at every level `l ≥ N₁`
     (signs `±1`; list index `< n_list`; centre = `T₂` root; `TreePairOK` at `(P.K, P.ct, P.C0, P.C1, l)`;
     short labels have slab `l`, regular labels slab `≥ C_* l`; regular centres have an acyclic induced
     ball of radius `⌊c_* R⌋`; at most `M_ctr` labels per (list, slab, short, centre); at most `M_slab`
     regular slabs per list whose enlarged balls of radius `⌈(C₁ + C2t) l⌉` contain a given vertex;
     at most `C_cnt e^{b_cnt R} Z` labels per (list, slab, short)); `hLow`; `hChangeEq`; `hEllRet`;
     `hEllUnret`; `hLabMult`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518

open CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ConcreteD CritFPTAS.ConcreteD4
open CritFPTAS.ConcreteCA1 CritFPTAS.SCLevels

/-! ## 1. Canonical `(N10)` constants and backbone bridge -/

/-- The polynomial exponent `B(d)` of `(N10)` (`SCN10.n10_exp`, `levels.md:126`). -/
def bN10 (d : ℕ) : ℕ :=
  if hd : 2 ≤ d then (SCN10.n10_exp.{0} d hd).choose else 0

/-- The positive prefactor `C(d)` of `(N10)` (`SCN10.n10_exp`, `levels.md:126`). -/
def cN10 (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then (SCN10.n10_exp.{0} d hd).choose_spec.choose else 1

theorem cN10_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cN10 d := by
  unfold cN10; rw [dif_pos hd]
  exact (SCN10.n10_exp.{0} d hd).choose_spec.choose_spec.1

/-- `(N10)` exponential form at the canonical constants `bN10 d`, `cN10 d`. -/
theorem n10_exp_canon {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (S : Finset V) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (F : Finset V → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    SCN10.hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => Real.exp (s * F J)) ≤
      cN10 d * t ^ (-(bN10 d : ℤ)) * s ^ 2 *
        SCClock.hcE G (fun _ => lamc d * Real.exp (-t)) S
          (fun J => Real.exp (s * F J) * SCN10.gradPlus G S F J) := by
  have hb : bN10 d = (SCN10.n10_exp.{0} d hd).choose := dif_pos hd
  have hc : cN10 d = (SCN10.n10_exp.{0} d hd).choose_spec.choose := dif_pos hd
  rw [hb, hc]
  exact (SCN10.n10_exp.{0} d hd).choose_spec.choose_spec.2 G hdeg S t ht ht1 F s hs

attribute [irreducible] bN10 cN10

/-- `B₁(d) = 8 B_{N10}(d) + 3` (`levels.md:153`, `LEVELS-VERDICT.md` §1.5). -/
def b1N11 (d : ℕ) : ℕ := 8 * bN10 d + 3

/-- `B₂(d) = B₁(d) + 1 = 8 B_{N10}(d) + 4` (`levels.md:205`, `LEVELS-VERDICT.md` §1.5). -/
def b2N13 (d : ℕ) : ℕ := b1N11 d + 1

/-- Bare-live words give a levels backbone on `P.GS` (`levels.md:7`, root `SCGreen.bare_path_mass_spec`). -/
theorem bbOf_isBackbone {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome) :
    IsBackbone P.GS (bbOf P w) t := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨⟨_, hnodup, hchain⟩, hlen, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  set l : List V := (SCGreen.barePath P w).reverse with hl_def
  have hl_len : l.length = t + 1 := by simp [hl_def, hlen]
  have hl_nodup : l.Nodup := List.nodup_reverse.2 hnodup
  have hl_chain : l.IsChain P.GS.Adj :=
    List.isChain_reverse.2 (hchain.imp fun _ _ h => h.symm)
  have hbb : ∀ (i : ℕ) (hi : i ≤ t), bbOf P w i = l[i]'(by omega) := fun i hi =>
    List.getD_eq_getElem l P.root (by omega)
  refine ⟨fun k hk => ?_, fun i j hi hj hij => ?_⟩
  · rw [hbb k (by omega), hbb (k + 1) (by omega)]
    exact List.isChain_iff_getElem.1 hl_chain k (by omega)
  · rw [hbb i hi, hbb j hj] at hij
    exact hl_nodup.getElem_inj_iff.1 hij

/-! ## 2. Proximity components, marks, retention, `𝒟(u)`, cutoffs, and announcement posterior -/

section GraphMarks

variable {V : Type} [Fintype V] [DecidableEq V] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Connected subset of a graph `H` (`levels.md:164`). -/
def isConn (H : SimpleGraph Λ) (C : Finset Λ) : Prop :=
  C.Nonempty ∧ ∀ α (hα : α ∈ C) β (hβ : β ∈ C),
    (H.induce (C : Set Λ)).Reachable ⟨α, hα⟩ ⟨β, hβ⟩

open Classical in
/-- Connected component of `α` in the subgraph of `H` induced by `S` (`∅` if `α ∉ S`). -/
def compOf (H : SimpleGraph Λ) (S : Finset Λ) (α : Λ) : Finset Λ :=
  if hα : α ∈ S then
    S.filter (fun β => ∃ hβ : β ∈ S, (H.induce (S : Set Λ)).Reachable ⟨α, hα⟩ ⟨β, hβ⟩)
  else ∅

theorem compOf_subset (H : SimpleGraph Λ) (S : Finset Λ) (α : Λ) : compOf H S α ⊆ S := by
  classical
  unfold compOf
  split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

theorem mem_compOf_self {H : SimpleGraph Λ} {S : Finset Λ} {α : Λ} (hα : α ∈ S) :
    α ∈ compOf H S α := by
  classical
  unfold compOf
  rw [dif_pos hα, mem_filter]
  exact ⟨hα, hα, SimpleGraph.Reachable.refl _⟩

theorem mem_compOf_iff {H : SimpleGraph Λ} {S : Finset Λ} {α β : Λ} (hα : α ∈ S) :
    β ∈ compOf H S α ↔ ∃ hβ : β ∈ S, (H.induce (S : Set Λ)).Reachable ⟨α, hα⟩ ⟨β, hβ⟩ := by
  classical
  unfold compOf
  rw [dif_pos hα, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem compOf_eq_of_mem {H : SimpleGraph Λ} {S : Finset Λ} {α β : Λ} (hα : α ∈ S)
    (hβ : β ∈ compOf H S α) : compOf H S β = compOf H S α := by
  classical
  obtain ⟨hβS, hreach⟩ := (mem_compOf_iff hα).1 hβ
  ext γ
  rw [mem_compOf_iff hβS, mem_compOf_iff hα]
  exact ⟨fun ⟨hγ, hr⟩ => ⟨hγ, hreach.trans hr⟩, fun ⟨hγ, hr⟩ => ⟨hγ, hreach.symm.trans hr⟩⟩

theorem compOf_disjoint_or_eq {H : SimpleGraph Λ} {S : Finset Λ} {α β : Λ}
    (hα : α ∈ S) (hβ : β ∈ S) :
    compOf H S α = compOf H S β ∨ Disjoint (compOf H S α) (compOf H S β) := by
  by_cases h : ∃ γ, γ ∈ compOf H S α ∧ γ ∈ compOf H S β
  · obtain ⟨γ, hγα, hγβ⟩ := h
    left
    rw [← compOf_eq_of_mem hα hγα, compOf_eq_of_mem hβ hγβ]
  · right
    rw [Finset.disjoint_left]
    intro γ hγα hγβ
    exact h ⟨γ, hγα, hγβ⟩

/-- Reachability inside `S` restricts to reachability inside a single component `compOf H S α`. -/
theorem isConn_compOf {H : SimpleGraph Λ} {S : Finset Λ} {α : Λ} (hα : α ∈ S) :
    isConn H (compOf H S α) := by
  refine ⟨⟨α, mem_compOf_self hα⟩, fun u hu v hv => ?_⟩
  obtain ⟨huS, hαu⟩ := (mem_compOf_iff hα).1 hu
  obtain ⟨hvS, hαv⟩ := (mem_compOf_iff hα).1 hv
  have huv : (H.induce (S : Set Λ)).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := hαu.symm.trans hαv
  obtain ⟨p⟩ := huv
  have hlift : ∀ {x y : (S : Set Λ)} (q : (H.induce (S : Set Λ)).Walk x y),
      (H.induce (S : Set Λ)).Reachable ⟨α, hα⟩ x →
      ∃ (hx : x.1 ∈ compOf H S α) (hy : y.1 ∈ compOf H S α),
        (H.induce (compOf H S α : Set Λ)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y q
    induction q with
    | @nil u =>
      intro hαu
      have hu : u.1 ∈ compOf H S α := (mem_compOf_iff hα).2 ⟨u.2, hαu⟩
      exact ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hxy q' ih =>
      intro hαx
      have hαy : (H.induce (S : Set Λ)).Reachable ⟨α, hα⟩ y := hαx.trans hxy.reachable
      obtain ⟨hy, hz, hyz⟩ := ih hαy
      have hx : x.1 ∈ compOf H S α := (mem_compOf_iff hα).2 ⟨x.2, hαx⟩
      have hstep : (H.induce (compOf H S α : Set Λ)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
      exact ⟨hx, hz, hstep.reachable.trans hyz⟩
  obtain ⟨hx, hy, hxy⟩ := hlift p hαu
  exact hxy

/-- Component size threshold `m_R` (`levels.md:148`): `1` in short classes, `max 1 ⌊c₀ R / l⌋₊` in
regular classes. -/
def threshM (c0 : ℝ) (l R : ℕ) (sh : Bool) : ℕ :=
  if sh then 1 else max 1 ⌊c0 * (R : ℝ) / (l : ℝ)⌋₊

/-- A mark `|S_α(σ)| > a` (`levels.md:151`). -/
def isMark (a : ℝ) (S : Λ → (V → Bool) → ℝ) (α : Λ) (σ : V → Bool) : Prop :=
  a < |S α σ|

open Classical in
/-- The finite set of marked labels at configuration `σ`. -/
def markedSet (a : ℝ) (S : Λ → (V → Bool) → ℝ) (σ : V → Bool) : Finset Λ :=
  univ.filter (fun α => isMark a S α σ)

/-- Retained mark: marked and in a marked component of size `≥ m_R(α)` (`levels.md:151, 200`). -/
def isRetained (H : SimpleGraph Λ) (mR : Λ → ℕ) (a : ℝ) (S : Λ → (V → Bool) → ℝ)
    (α : Λ) (σ : V → Bool) : Prop :=
  isMark a S α σ ∧ mR α ≤ (compOf H (markedSet a S σ) α).card

/-- Unretained mark: marked and in a marked component of size `< m_R(α)` (`levels.md:209`). -/
def isUnretained (H : SimpleGraph Λ) (mR : Λ → ℕ) (a : ℝ) (S : Λ → (V → Bool) → ℝ)
    (α : Λ) (σ : V → Bool) : Prop :=
  isMark a S α σ ∧ (compOf H (markedSet a S σ) α).card < mR α

/-- Count `N(σ)` of marks belonging to large components (`levels.md:151`). -/
def markCount (H : SimpleGraph Λ) (mR : Λ → ℕ) (a : ℝ) (S : Λ → (V → Bool) → ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ α : Λ, Probe3LEVELS.ind (isRetained H mR a S α σ)

/-- Valid collections `𝒞` for `𝒟(u)` (`levels.md:164`): pairwise disjoint connected sets, each
of size at least the threshold of every member. -/
def ValidColl (H : SimpleGraph Λ) (mR : Λ → ℕ) (𝒞 : Finset (Finset Λ)) : Prop :=
  (∀ C ∈ 𝒞, isConn H C ∧ ∀ α ∈ C, mR α ≤ C.card) ∧
  (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → Disjoint C₁ C₂)

theorem validColl_empty (H : SimpleGraph Λ) (mR : Λ → ℕ) : ValidColl H mR ∅ := by
  refine ⟨fun C hC => absurd hC (notMem_empty C), fun C₁ hC₁ => absurd hC₁ (notMem_empty C₁)⟩

/-- Value of a collection `𝒞` on `u : Λ → ℝ` (`levels.md:163`). -/
def collVal (u : Λ → ℝ) (𝒞 : Finset (Finset Λ)) : ℝ :=
  ∑ C ∈ 𝒞, (C.card : ℝ) * (max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0) ^ 2

open Classical in
/-- **The functional `𝒟(u)`** (`levels.md:163`): maximum of `collVal u 𝒞` over valid collections. -/
def dFunc (H : SimpleGraph Λ) (mR : Λ → ℕ) (u : Λ → ℝ) : ℝ :=
  (univ.filter (ValidColl H mR)).sup'
    ⟨∅, mem_filter.2 ⟨mem_univ _, validColl_empty H mR⟩⟩ (collVal u)

/-- Piecewise-linear cutoff ramp from `0` (at `≤ lo`) to `1` (at `≥ hi`). -/
def ramp (lo hi x : ℝ) : ℝ := min 1 (max 0 ((x - lo) / (hi - lo)))

/-- Cutoff `u'_α(θ)` on `(L θ)_α / a` from `1/8` to `1/4` (`levels.md:166`, `C_ann = 1` in `(N12)`). -/
def uPrime (a : ℝ) (L : Λ → V → ℝ) (θ : V → Bool) (α : Λ) : ℝ :=
  ramp (1 / 8) (1 / 4) ((∑ z, L α z * Probe3LEVELS.ind (θ z = true)) / a)

/-- Cutoff `u''_α(σ)` on `|S_α(σ) - mS_α| / a` from `1/4` to `1/2` (`levels.md:166`). -/
def uDPrime (a : ℝ) (S : Λ → (V → Bool) → ℝ) (mS : Λ → ℝ) (α : Λ) (σ : V → Bool) : ℝ :=
  ramp (1 / 4) (1 / 2) (|S α σ - mS α| / a)

/-- Good connected pieces in the spanning-tree decomposition (`levels.md:183–185`): connected sets
`I` of size `1 ≤ |I| ≤ m + 1` with `≥ max 1 (m / 32)` elements where `0 < u α`. -/
def IsGoodPiece (H : SimpleGraph Λ) (mR : Λ → ℕ) (u : Λ → ℝ) (I : Finset Λ) : Prop :=
  isConn H I ∧ (∀ α ∈ I, I.card ≤ mR α + 1) ∧
  (∀ α ∈ I, max 1 (mR α / 32) ≤ (I.filter (fun β => 0 < u β)).card)

/-- Announcement posterior expectation `π_A f` at time `t` (`levels.md:155`, `SCN10Defs.lean:105`):
hard-core law on `availS G univ A` at activity `λ_c e^{-t}`, unioned with `A`. -/
def piAnn (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (t : ℝ) (A : Finset V)
    (f : (V → Bool) → ℝ) : ℝ :=
  SCClock.hcE G (fun _ => lamc d * Real.exp (-t)) (SCN10.availS G univ A)
    (fun J => f (bv (A ∪ J)))

/-- Independent `Bernoulli(p)` law on `θ : V → Bool` (`levels.md:155, 180`). -/
def bernLaw (V : Type) [Fintype V] (p : ℝ) (θ : V → Bool) : ℝ :=
  ∏ z : V, if θ z then p else 1 - p

end GraphMarks

/-! ## 3. Candidate-label geometry, single-level systems, multi-level records, and `TreeAt` -/

/-- The `(N7)/(N8)` representation at a fixed walk-length multiplier `C2t` (`SCLevelsStmts.lean:245`). -/
def TreeAt (d K C2t : ℕ) (ct C0 C1 : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ce : ℝ, 0 ≤ Ce ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : SCCutsPre.Cut V d) (r : ℕ), 1 ≤ r →
        TreePairOK G d K ct C0 C1 r a T₁ T₂ →
        ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
          (∀ σ, 0 < SCCutsPre.muC G d σ →
            nestS G d a T₁ T₂ σ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
          (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ →
            |cz z σ| ≤ Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2t * r) z) ∧
          (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * r) * xiW d T₁) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
            |nestS G d a T₁ T₂ σ - nestS G d a T₁ T₂ (SCProb.flipAt σ z)| ≤
              Ce * Real.exp (ε * r) * qW d a T₁ T₂ z)

/-- Fixed geometric parameters of the §4.2–§4.3 candidate-label system (`levels.md:148–153, 199–202`). -/
structure LabGeom where
  K : ℕ
  ct : ℝ
  C0 : ℝ
  C1 : ℝ
  nList : ℕ
  Mctr : ℕ
  Mslab : ℕ
  K0 : ℕ
  cstar : ℝ
  c0 : ℝ
  Cstar : ℕ
  Ccnt : ℝ
  bcnt : ℝ

/-- Admissibility of `LabGeom` relative to the `(N8)` walk-length multiplier `C2t` (`levels.md:149–150`). -/
def LabGeom.Ok (P : LabGeom) (C2t : ℕ) : Prop :=
  1 / 4 ≤ P.ct ∧ P.ct ≤ 1 / 2 ∧ 0 ≤ P.C0 ∧ 1 ≤ P.C1 ∧
  1 ≤ P.nList ∧ 1 ≤ P.Mctr ∧ 1 ≤ P.Mslab ∧
  0 < P.cstar ∧ 0 < P.c0 ∧ 1 ≤ P.Cstar ∧ 0 ≤ P.Ccnt ∧ 0 ≤ P.bcnt ∧
  2 * (⌈P.C1⌉₊ + 1) < P.K0 ∧
  P.c0 * (P.K0 : ℝ) ≤ P.cstar / 4 ∧
  2 ≤ P.c0 * (P.Cstar : ℝ) ∧
  P.C1 + (C2t : ℝ) + 2 ≤ (P.cstar / 4) * (P.Cstar : ℝ) ∧
  2 ≤ P.cstar * (P.Cstar : ℝ)

/-- Every `(K, ct, C0, C1, cstar, C2t)` extends to an admissible `LabGeom` (non-vacuity of `LabGeom.Ok`). -/
theorem exists_labGeom_ok {K C2t : ℕ} {ct C0 C1 cstar : ℝ} (hct1 : 1 / 4 ≤ ct) (hct2 : ct ≤ 1 / 2)
    (hC0 : 0 ≤ C0) (hC1 : 1 ≤ C1) (hcs : 0 < cstar) :
    ∃ P : LabGeom, P.K = K ∧ P.ct = ct ∧ P.C0 = C0 ∧ P.C1 = C1 ∧ P.cstar = cstar ∧ P.Ok C2t := by
  let K0 : ℕ := 2 * (⌈C1⌉₊ + 1) + 1
  have hK0pos : (0 : ℝ) < (K0 : ℝ) := by positivity
  let c0 : ℝ := cstar / (4 * (K0 : ℝ))
  have hc0pos : 0 < c0 := div_pos hcs (by positivity)
  let Cstar : ℕ := max (max ⌈2 / c0⌉₊ ⌈4 * (C1 + (C2t : ℝ) + 2) / cstar⌉₊) (max ⌈2 / cstar⌉₊ 1)
  refine ⟨⟨K, ct, C0, C1, 1, 1, 1, K0, cstar, c0, Cstar, 1, 0⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hC1le : (⌈2 / c0⌉₊ : ℝ) ≤ (Cstar : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2le : (⌈4 * (C1 + (C2t : ℝ) + 2) / cstar⌉₊ : ℝ) ≤ (Cstar : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3le : (⌈2 / cstar⌉₊ : ℝ) ≤ (Cstar : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4le : 1 ≤ Cstar := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨hct1, hct2, hC0, hC1, le_rfl, le_rfl, le_rfl, hcs, hc0pos, hC4le, zero_le_one, le_rfl,
    by dsimp [K0]; omega, ?_, ?_, ?_, ?_⟩
  · dsimp [c0]; field_simp; exact le_rfl
  · have h1 : 2 / c0 ≤ (Cstar : ℝ) := (Nat.le_ceil _).trans hC1le
    rwa [div_le_iff₀ hc0pos, mul_comm] at h1
  · have h1 : 4 * (C1 + (C2t : ℝ) + 2) / cstar ≤ (Cstar : ℝ) := (Nat.le_ceil _).trans hC2le
    rw [div_le_iff₀ hcs] at h1
    linarith
  · have h1 : 2 / cstar ≤ (Cstar : ℝ) := (Nat.le_ceil _).trans hC3le
    rwa [div_le_iff₀ hcs, mul_comm] at h1

/-- A candidate-label system at a single level `l` (`levels.md:148, 199–202`). -/
structure LabLevel (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) (Λ : Type) where
  lst : Λ → ℕ
  slab : Λ → ℕ
  sh : Λ → Bool
  ctr : Λ → V
  aPre : Λ → V
  T₁ : Λ → SCCutsPre.Cut V d
  T₂ : Λ → SCCutsPre.Cut V d
  sgn : Λ → ℝ

namespace LabLevel

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {Λ : Type}

/-- Signed nested-pair change `S_α(σ)` of label `α`. -/
def S (L : LabLevel V d Λ) (G : SimpleGraph V) [DecidableRel G.Adj] (α : Λ) (σ : V → Bool) : ℝ :=
  L.sgn α * nestS G d (L.aPre α) (L.T₁ α) (L.T₂ α) σ

/-- Proximity graph `prox` on `Λ` at level `l` (`levels.md:148`): distinct labels in the same
`(list, slab, short)` class at graph distance `≤ K₀ l`. -/
def prox (L : LabLevel V d Λ) (G : SimpleGraph V) (K0 l : ℕ) : SimpleGraph Λ where
  Adj α β := α ≠ β ∧ L.lst α = L.lst β ∧ L.slab α = L.slab β ∧ L.sh α = L.sh β ∧
    G.edist (L.ctr α) (L.ctr β) ≤ ((K0 * l : ℕ) : ℕ∞)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, by
    rw [SimpleGraph.edist_comm]; exact h.2.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Threshold `m_R(α)` of label `α` at level `l`. -/
def mR (L : LabLevel V d Λ) (c0 : ℝ) (l : ℕ) (α : Λ) : ℕ :=
  threshM c0 l (L.slab α) (L.sh α)

theorem mR_eq_of_prox (L : LabLevel V d Λ) (G : SimpleGraph V) (K0 l : ℕ) (c0 : ℝ)
    {α β : Λ} (h : (L.prox G K0 l).Adj α β) : L.mR c0 l α = L.mR c0 l β := by
  unfold mR; rw [h.2.2.1, h.2.2.2.1]

theorem one_le_mR (L : LabLevel V d Λ) (c0 : ℝ) (l : ℕ) (α : Λ) : 1 ≤ L.mR c0 l α := by
  unfold mR threshM; split_ifs <;> [exact le_rfl; exact le_max_left _ _]

/-- The finite set of slab values present in `L`. -/
def slabs [Fintype Λ] (L : LabLevel V d Λ) : Finset ℕ := univ.image L.slab

open Classical in
/-- Candidate count in list `j`, slab `R` (`levels.md:153`). -/
def slabCnt [Fintype Λ] (L : LabLevel V d Λ) (j R : ℕ) : ℕ :=
  (univ.filter (fun α => L.lst α = j ∧ L.slab α = R)).card

end LabLevel

open Classical in
/-- **Purely structural/geometric specification of a candidate-label system at level `l`**
(`levels.md:148–150, 199–202, 211`): signs `±1`, list bound, center = root, `TreePairOK`,
short/regular slab split, acyclic regular balls of radius `⌊c_* R⌋₊`, bounded center multiplicity
per `(list, slab, short)`, bounded enlarged-ball overlap across regular slabs (radius
`⌈(C₁ + C2t) l⌉₊`), and candidate counts `≤ C_cnt e^{b_cnt R} Z`. -/
def LabLevelOK {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (P : LabGeom) (C2t l : ℕ) (Zc : ℝ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (L : LabLevel V d Λ) : Prop :=
  (∀ α, L.sgn α = 1 ∨ L.sgn α = -1) ∧
  (∀ α, L.lst α < P.nList) ∧
  (∀ α, L.ctr α = (L.T₂ α).lab []) ∧
  (∀ α, TreePairOK G d P.K P.ct P.C0 P.C1 l (L.aPre α) (L.T₁ α) (L.T₂ α)) ∧
  (∀ α, L.sh α = true → L.slab α = l) ∧
  (∀ α, L.sh α = false → P.Cstar * l ≤ L.slab α) ∧
  (∀ α, L.sh α = false →
    (G.induce (SC.Phi.Geo3.ballLv G (L.ctr α) ⌊P.cstar * (L.slab α : ℝ)⌋₊)).IsAcyclic) ∧
  (∀ j R b u,
    (univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = b ∧ L.ctr α = u)).card ≤ P.Mctr) ∧
  (∀ j z,
    ((univ.image L.slab).filter (fun R => ∃ α : Λ, L.lst α = j ∧ L.slab α = R ∧ L.sh α = false ∧
      z ∈ SC.Phi.Geo3.ballLv G (L.ctr α) ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊)).card ≤ P.Mslab) ∧
  (∀ j R b,
    ((univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = b)).card : ℝ) ≤
      P.Ccnt * Real.exp (P.bcnt * R) * Zc)

section MultiLevelRecord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Recordable items through depth `r`** (`levels.md:203–207`): pairs `(l, C)` with `N₁ ≤ l ≤ r`,
`C` a connected subset of `Λ l` of size at least the threshold of every member. -/
abbrev RecItem (G : SimpleGraph V) (d : ℕ) (P : LabGeom) (N1 r : ℕ)
    (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    (Ls : ∀ l, LabLevel V d (Λ l)) : Type :=
  { p : (l : Fin (r + 1)) × Finset (Λ l.val) //
      N1 ≤ p.1.val ∧ isConn ((Ls p.1.val).prox G P.K0 p.1.val) p.2 ∧
      ∀ α ∈ p.2, (Ls p.1.val).mR P.c0 p.1.val α ≤ p.2.card }

/-- Level of a recorded item (`Probe3LEVELS.n13_hyp`). -/
def recLev {G : SimpleGraph V} {d : ℕ} {P : LabGeom} {N1 r : ℕ}
    {Λ : ℕ → Type} [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    {Ls : ∀ l, LabLevel V d (Λ l)} (S : RecItem G d P N1 r Λ Ls) : ℝ :=
  (S.1.1.val : ℝ)

/-- Size of a single recorded item (`Probe3LEVELS.n13_hyp`). -/
def recItemSz {G : SimpleGraph V} {d : ℕ} {P : LabGeom} {N1 r : ℕ}
    {Λ : ℕ → Type} [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    {Ls : ∀ l, LabLevel V d (Λ l)} (S : RecItem G d P N1 r Λ Ls) : ℝ :=
  (S.1.2.card : ℝ)

open Classical in
/-- **The record `Rec_r(σ)`** (`levels.md:203`): all large marked components across levels
`l ∈ [N₁, r]`. -/
def recSet (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (P : LabGeom) (N1 r : ℕ) (δ : ℝ)
    (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    (Ls : ∀ l, LabLevel V d (Λ l)) (σ : V → Bool) :
    Finset (RecItem G d P N1 r Λ Ls) :=
  univ.filter fun S =>
    ∃ α ∈ S.1.2,
      S.1.2 = compOf ((Ls S.1.1.val).prox G P.K0 S.1.1.val)
        (markedSet (Real.exp (-δ * S.1.1.val)) ((Ls S.1.1.val).S G) σ) α

/-- Total size `Σ_{S ∈ q} |S|` of a record value `q` (`levels.md:205`). -/
def recSz {G : SimpleGraph V} {d : ℕ} {P : LabGeom} {N1 r : ℕ}
    {Λ : ℕ → Type} [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    {Ls : ∀ l, LabLevel V d (Λ l)} (q : Finset (RecItem G d P N1 r Λ Ls)) : ℝ :=
  ∑ S ∈ q, recItemSz S

theorem recSz_nonneg {G : SimpleGraph V} {d : ℕ} {P : LabGeom} {N1 r : ℕ}
    {Λ : ℕ → Type} [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    {Ls : ∀ l, LabLevel V d (Λ l)} (q : Finset (RecItem G d P N1 r Λ Ls)) : 0 ≤ recSz q :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

end MultiLevelRecord

/-! ## 4. The purely structural CA-1 record interface (`RowRecAt`, `CA1SlotRowsIface`) -/

section CA1Interface

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Long levels rows of `rp` in window `(m₁, o₁)` (`ConcreteDDefs.lean:391`, `ConcreteD4Defs.lean:352`). -/
def winLongRows {d t co nR : ℕ} (rp : RowRep V d t co nR) (m₁ o₁ : ℕ) :
    Finset (Idx13 d t co nR) :=
  (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false)

/-- **Purely structural record interface on a `RowRep`** (CA-1 obligation; ZERO probabilistic
hypotheses): for every window `(m₁, o₁)`, there is a multi-level candidate-label system `(Λ, Ls)`
and a row-change-to-label map `lab` satisfying:
1. `hLabOK` (`levels.md:148–150, 199–202`): `LabLevelOK` at every level `l ≥ N₁`;
2. `hLow` (`levels.md:198, 221, 240`): no static gate `ℓ_i ≤ r < R_i` below `N₁`;
3. `hChangeEq` (`levels.md:195, 200`; D6-LV1): actual `rowS` equals the candidate label's `S`;
4. `hEllRet` (`levels.md:221, 236`): `ℓ_i(σ) ≤ r < R_i` implies some nested change `(i, k)` has a
   retained mark at some level `l ∈ [N₁, r]`;
5. `hEllUnret` (`levels.md:221, 238`): `r < ℓ_i(σ)` implies no mark at level `r` is retained;
6. `hLabMult` (`levels.md:209`; `n14_rows_of_labels`): at most `m_lab` row-changes share a label. -/
def RowRecAt (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (v : ℕ → V)
    (rc : RowCst) (P : LabGeom) (C2t m_lab N1 : ℕ) (δ : ℝ) (rp : RowRep V d t rc.co rc.nR) : Prop :=
  ∀ (m₁ o₁ : ℕ),
    let J := winLongRows rp m₁ o₁
    ∃ (Λ : ℕ → Type) (_ : ∀ l, Fintype (Λ l)) (_ : ∀ l, DecidableEq (Λ l))
      (Ls : ∀ l, LabLevel V d (Λ l))
      (lab : ∀ l, {x : {i // i ∈ J} × Fin 3 // l < rp.F.R x.1.1} → Λ l),
      (∀ l, N1 ≤ l → LabLevelOK G d P C2t l (zN5 G d (bbList v t)) (Ls l)) ∧
      (∀ i ∈ J, ∀ σ r, r < N1 → r < rp.F.R i → r < ellC rp i σ) ∧
      (∀ l, N1 ≤ l → ∀ x : {i // i ∈ J} × Fin 3, ∀ (hR : l < rp.F.R x.1.1), ∀ σ,
        rowS G v rp.F l (x.1.1, x.2) σ = (Ls l).S G (lab l ⟨x, hR⟩) σ) ∧
      (∀ r, N1 ≤ r → ∀ σ (i : {i // i ∈ J}), (hR : r < rp.F.R i.1) → ellC rp i.1 σ ≤ r →
        ∃ l, N1 ≤ l ∧ ∃ (hlr : l ≤ r) (k : Fin 3),
          isRetained ((Ls l).prox G P.K0 l) ((Ls l).mR P.c0 l) (Real.exp (-δ * l))
            ((Ls l).S G) (lab l ⟨(i, k), lt_of_le_of_lt hlr hR⟩) σ) ∧
      (∀ r, N1 ≤ r → ∀ σ (x : {i // i ∈ J} × Fin 3), (hR : r < rp.F.R x.1.1) → r < ellC rp x.1.1 σ →
        ¬ isRetained ((Ls r).prox G P.K0 r) ((Ls r).mR P.c0 r) (Real.exp (-δ * r))
            ((Ls r).S G) (lab r ⟨x, hR⟩) σ) ∧
      (∀ l, N1 ≤ l → ∀ α : Λ l,
        ((univ : Finset {x : {i // i ∈ J} × Fin 3 // l < rp.F.R x.1.1}).filter
          (fun x => lab l x = α)).card ≤ m_lab)

/-! ### Constants of the interface (review round, P2/P3/P5)

The thresholds at which CA-1 defines its one fixed rows map are **named Lean definitions** of SC-LEVELS:
`C2tLV` (the least `(N8)` walk-length multiplier with `TreeAt`), `deltaLV` and `N1LV` (the canonical
thresholds of `SlotBoundStmt`, the slot-free form of the (N15)+(N18) bound). They are canonical choices: by
proof irrelevance they depend only on their arguments, never on a proof, so CA-1 can name them before it
defines its rows (`ell` = first retained level at threshold `exp(-δ l)` from level `N1`). -/

/-- `c_t = 1/2 - 1/A₀` with `A₀ = max 4 (C_B + 1)` (the `[WIN]` value, `SCLevelsStmts.lean:420`). -/
def ctRC (rc : RowCst) : ℝ := 1 / 2 - 1 / ((max 4 (rc.CB + 1) : ℕ) : ℝ)

/-- **The `(C₋, C₊)` condition** (review round P5): the hypotheses `hA2` (`b₋ < c₁`) and `hE`
(`b₊ < min(c₁, c₂(1))/2`) of `Probe3LEVELS.kappa0_pos` (`Probe3LEVELSN15.lean:480`) in their `ε → 0`
limit, i.e. the weakest form this proof route needs (`ε = ε(1/M₀)` is then made small through `δ`),
plus `3 ≤ C₋, C₊` (`RowsIface4`). Sufficient Nat condition: `cmCpOK_of_nat` (`13 ≤ C₋`,
`24 C₋ + 1 ≤ C₊`); the frozen v0 condition `25 ≤ C₋`, `48 C₋ + 1 ≤ C₊` implies it. -/
def CmCpOK (d : ℕ) (rc : RowCst) : Prop :=
  3 ≤ rc.Cm ∧ 3 ≤ rc.Cp ∧
  b5N5 d / (rc.Cm : ℝ) < c1N9 d (ctRC rc) 0 ∧
  b5N5 d / (rc.Cp : ℝ) < min (c1N9 d (ctRC rc) 0) (c2N9 d (ctRC rc) rc.Cm 1 0) / 2

theorem ctRC_bounds (rc : RowCst) : 1 / 4 ≤ ctRC rc ∧ ctRC rc ≤ 1 / 2 := by
  have hA0 : (4 : ℝ) ≤ ((max 4 (rc.CB + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 (rc.CB + 1)
  have h1 : 1 / ((max 4 (rc.CB + 1) : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ 1 / ((max 4 (rc.CB + 1) : ℕ) : ℝ) := by positivity
  unfold ctRC; constructor <;> linarith

/-- A sufficient Nat condition for `CmCpOK` (for CA-1's `rcTrue`: `C₋ = 97` needs `C₊ ≥ 2329`). -/
theorem cmCpOK_of_nat {d : ℕ} (hd : 2 ≤ d) {rc : RowCst} (hCm : 13 ≤ rc.Cm)
    (hCp : 24 * rc.Cm + 1 ≤ rc.Cp) : CmCpOK d rc := by
  obtain ⟨hct1, hct2⟩ := ctRC_bounds rc
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hCmr : (13 : ℝ) ≤ rc.Cm := by exact_mod_cast hCm
  have hCpr : 24 * (rc.Cm : ℝ) + 1 ≤ rc.Cp := by exact_mod_cast hCp
  have hc1 : c1N9 d (ctRC rc) 0 = ctRC rc * Real.log d := by unfold c1N9; ring
  have hCmpos : (0 : ℝ) < rc.Cm := by linarith
  have hCppos : (0 : ℝ) < rc.Cp := by linarith
  have hmin4 : min (1 / (4 * (rc.Cm : ℝ))) (ctRC rc) = 1 / (4 * (rc.Cm : ℝ)) := by
    apply min_eq_left
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc2 : c2N9 d (ctRC rc) rc.Cm 1 0 = Real.log d / (4 * (rc.Cm : ℝ)) := by
    unfold c2N9; rw [hmin4]; field_simp; ring
  have hk : 1 ≤ ctRC rc * (4 * (rc.Cm : ℝ)) := by nlinarith
  have hmin : min (c1N9 d (ctRC rc) 0) (c2N9 d (ctRC rc) rc.Cm 1 0) = Real.log d / (4 * (rc.Cm : ℝ)) := by
    rw [hc1, hc2]; apply min_eq_right
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk hL.le]
  have hk2 : 3 < ctRC rc * (rc.Cm : ℝ) := by nlinarith
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hc1]; unfold b5N5
    rw [div_lt_iff₀ hCmpos]
    nlinarith [mul_lt_mul_of_pos_left hk2 hL]
  · rw [hmin]; unfold b5N5
    rw [div_lt_iff₀ hCppos]
    have : Real.log d / (4 * (rc.Cm : ℝ)) / 2 * (rc.Cp : ℝ) = Real.log d * ((rc.Cp : ℝ) / (8 * (rc.Cm : ℝ))) := by
      field_simp; ring
    rw [this]
    have h3 : (3 : ℝ) < (rc.Cp : ℝ) / (8 * (rc.Cm : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_lt_mul_of_pos_left h3 hL]

open Classical in
/-- **The `(N8)` walk-length multiplier of SC-LEVELS** (review round P3): the least `C2t` with `TreeAt`
(`0` if there is none; there always is one, `SCLevelsN1518.treeAt_exists`). It depends only on
`(d, K, c_t, C₀, C₁)`, so CA-1 can fix the remaining `LabGeom` fields (`K₀, c_*, c₀, C_*`) after it. -/
def C2tLV (d K : ℕ) (ct C0 C1 : ℝ) : ℕ :=
  if h : ∃ C2t : ℕ, TreeAt d K C2t ct C0 C1 then Nat.find h else 0

theorem C2tLV_spec {d K : ℕ} {ct C0 C1 : ℝ} (h : ∃ C2t : ℕ, TreeAt d K C2t ct C0 C1) :
    TreeAt d K (C2tLV d K ct C0 C1) ct C0 C1 := by
  classical
  unfold C2tLV; rw [dif_pos h]; exact Nat.find_spec h

/-- **The slot-free (N15)+(N18) bound** (`levels.md:227–263`): thresholds `δ_max`, then `N₁^min(δ)`, then
one prefactor `C` and rate `κ`, valid at every directed problem, bare-live word and row system with
`RepOK` and `RowRecAt` at `(N₁, δ)`. Proved from the nodes in `SCLevelsN1518.slotBound_of_nodes`. -/
def SlotBoundStmt (d : ℕ) (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ) : Prop :=
  ∃ δmax : ℝ, 0 < δmax ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
    ∃ N1min : ℕ, 1 ≤ N1min ∧ ∀ N1 : ℕ, N1min ≤ N1 →
      ∃ (C κ : ℝ), 0 < C ∧ 0 < κ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (Pd : DirectedProblem V d) {t : ℕ} (w : Word d t),
          (Pd.bareRun w).isSome → ∀ rp : RowRep V d t rc.co rc.nR, RepOK (P := Pd) rc w rp →
          RowRecAt Pd.GS d t (bbOf Pd w) rc P C2t m_lab N1 δ rp →
          PerLevelN15 (P := Pd) C κ w rp rc.Cm rc.Cp ∧ PerLevelN18 Pd C w rp

open Classical in
/-- **The named mark-threshold exponent bound** `δ_LV` (review round P2): the canonical `δ_max` of
`SlotBoundStmt` at `C2t = C2tLV`, `1` if the statement fails. -/
def deltaLV (d : ℕ) (rc : RowCst) (P : LabGeom) (m_lab : ℕ) : ℝ :=
  if h : SlotBoundStmt d rc P (C2tLV d P.K P.ct P.C0 P.C1) m_lab then Classical.choose h else 1

open Classical in
/-- **The named lowest test level** `N₁^LV(δ)` (review round P2): the canonical `N₁^min(δ)` of
`SlotBoundStmt` for `0 < δ ≤ δ_LV`, `1` otherwise. -/
def N1LV (d : ℕ) (rc : RowCst) (P : LabGeom) (m_lab : ℕ) (δ : ℝ) : ℕ :=
  if h : SlotBoundStmt d rc P (C2tLV d P.K P.ct P.C0 P.C1) m_lab then
    if hδ : 0 < δ ∧ δ ≤ Classical.choose h then
      Classical.choose ((Classical.choose_spec h).2 δ hδ.1 hδ.2)
    else 1
  else 1

theorem deltaLV_pos (d : ℕ) (rc : RowCst) (P : LabGeom) (m_lab : ℕ) : 0 < deltaLV d rc P m_lab := by
  classical
  unfold deltaLV
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

/-- **The thresholds are valid** whenever `SlotBoundStmt` holds at `C2tLV`. -/
theorem thr_spec {d : ℕ} {rc : RowCst} {P : LabGeom} {m_lab : ℕ}
    (h : SlotBoundStmt d rc P (C2tLV d P.K P.ct P.C0 P.C1) m_lab) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ deltaLV d rc P m_lab) {N1 : ℕ} (hN1 : N1LV d rc P m_lab δ ≤ N1) :
    ∃ (C κ : ℝ), 0 < C ∧ 0 < κ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (Pd : DirectedProblem V d) {t : ℕ} (w : Word d t),
        (Pd.bareRun w).isSome → ∀ rp : RowRep V d t rc.co rc.nR, RepOK (P := Pd) rc w rp →
        RowRecAt Pd.GS d t (bbOf Pd w) rc P (C2tLV d P.K P.ct P.C0 P.C1) m_lab N1 δ rp →
        PerLevelN15 (P := Pd) C κ w rp rc.Cm rc.Cp ∧ PerLevelN18 Pd C w rp := by
  classical
  have hδ' : δ ≤ Classical.choose h := by
    have := hδle; unfold deltaLV at this; rwa [dif_pos h] at this
  have hN1' : Classical.choose ((Classical.choose_spec h).2 δ hδ hδ') ≤ N1 := by
    have := hN1; unfold N1LV at this; rwa [dif_pos h, dif_pos ⟨hδ, hδ'⟩] at this
  exact (Classical.choose_spec ((Classical.choose_spec h).2 δ hδ hδ')).2 N1 hN1'

/-- **The CA-1 row+record obligation at a general slot `S`** (INTERFACE-PENDING, owner CA-1; review
round v1). CA-1 supplies its constants **once**: `rc₀` with `CmCpOK`, the label geometry `P` with
`P.Ok (C2tLV …)`, the multiplicity `m_lab`, and **one** pair `(δ, N₁)` with `0 < δ ≤ deltaLV` and
`N1LV δ ≤ N₁` (for example `δ := deltaLV …`, `N₁ := max (N1LV …) N_geo`). At these fixed values its one
rows map `rep` must satisfy, at every `InstOKA (famA hd S) 1 p x`:
* `RepOK4` and `EnvDom4` (already CA-1's obligations in `RepSpec4`, `ConcreteD4Defs.lean:369`);
* `RowRecAt` at `(N₁, δ)` and `C2t = C2tLV d P.K P.ct P.C0 P.C1`, i.e. for every window a label system
  with the six clauses of `RowRecAt`; in particular `LabLevelOK` (signs, list bound, centre = root,
  `TreePairOK`, short/regular slab split, **acyclic regular balls of radius `⌊c_* R⌋`** (needs (P4)),
  **centre multiplicity `≤ M_ctr`**, **enlarged-ball slab overlap `≤ M_slab`** (needs neighbour
  comparability), **candidate counts `≤ C_cnt e^{b_cnt R} Z`** (needs `Σ_{N(path)} V₀ ≤ C Z`)), and
  `ell` = first retained level from `N₁` (constructor `SCLevelsN1518.rowRecAt_of_winLabels`).
The analytic `TreeAt` (N7)/(N8) clause of the v0 interface is gone: SC-LEVELS discharges it at `C2tLV`
(`SCLevelsN1518.treeAt_C2tLV`). The geometry clauses are costed in `reports/LVN1518-design.md` §7. -/
def CA1SlotRowsIface {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∃ (rc₀ : RowCst) (P : LabGeom) (m_lab : ℕ) (δ : ℝ) (N1 : ℕ),
    CmCpOK d rc₀ ∧ SCTransport.IsPathCost d rc₀.Z₃ ∧ 0 ≤ rc₀.mult ∧ 1 ≤ rc₀.co ∧ 1 ≤ m_lab ∧
    P.Ok (C2tLV d P.K P.ct P.C0 P.C1) ∧
    0 < δ ∧ δ ≤ deltaLV d rc₀ P m_lab ∧ N1LV d rc₀ P m_lab δ ≤ N1 ∧
    ∀ (p : Par) (x : Instc d), InstOKA (famA (Qd := Qd) hd S) 1 p x →
      ∃ rep : Word d x.t → StopsDat ((famA (Qd := Qd) hd S).instA p x).K
          ((famA (Qd := Qd) hd S).instA p x).X.toV2 →
          AtomA ((famA (Qd := Qd) hd S).instA p x) → RowRep x.V d x.t rc₀.co rc₀.nR,
        (∀ w, (x.P.bareRun w).isSome → ∀ dat a, RepOK4 (P := x.P) rc₀ w (rep w dat a)) ∧
        EnvDom4 ((famA (Qd := Qd) hd S).instA p x) rc₀.Cm rc₀.Cp rep ∧
        (∀ w, (x.P.bareRun w).isSome → ∀ dat a,
          RowRecAt x.P.GS d x.t (bbOf x.P w) rc₀ P (C2tLV d P.K P.ct P.C0 P.C1) m_lab N1 δ
            (rep w dat a))

end CA1Interface

/-! ## 5. Node statement shapes (`SCLevelsN1518Nodes.lean`) and target shapes (`SCLevelsN1518.lean`) -/

/-- **Node 1 (`n12_ann_post`)** — `(N12)` announcement posterior bound (`levels.md:155–160`):
for `(N7)`-represented `S`, `A ∈ indepSets G univ`, `0 ≤ t`:
`|π_A S| ≤ ε + λ_c t Σ_z L_z + Σ_{z ∈ A} L_z`. (Quick node, proved in `SCLevelsN1518N_n12_ann_post.lean`.) -/
def N12AnnPostStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ), 0 ≤ t → ∀ A : Finset V, A ∈ indepSets G univ →
    ∀ (S ξ : (V → Bool) → ℝ) (c : V → (V → Bool) → ℝ) (L : V → ℝ) (ε : ℝ),
      (∀ z, 0 ≤ L z) → 0 ≤ ε →
      (∀ σ, 0 < SCCutsPre.muC G d σ → S σ = ∑ z, c z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) →
      (∀ z σ, c z (SCProb.flipAt σ z) = c z σ) →
      (∀ z σ, 0 < SCCutsPre.muC G d σ → |c z σ| ≤ L z) →
      (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ ε) →
      |piAnn G d t A S| ≤ ε + lamc d * t * ∑ z, L z + ∑ z ∈ A, L z

/-- **Node 2 (`n11_d_decomp`)** — properties of `𝒟(u)` (`levels.md:162–168`):
(a) `markCount ≤ 16 (𝒟(u') + 𝒟(u''))` whenever `|mS_α| ≤ a/4 + (L θ)_α`;
(b) supporting-slope one-sided flip bound for `𝒟(u'')` with `Σ b_α² = 𝒟(u'')`;
(c) coordinate Lipschitz bound for `𝒟(u')` in `θ`;
(d) monotonicity of `𝒟(u')` in `θ`. (Quick node, proved in `SCLevelsN1518N_n11_d_decomp.lean`.) -/
def N11DDecompStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) (mR : Λ → ℕ), (∀ α β, H.Adj α β → mR α = mR β) →
    ∀ (a : ℝ), 0 < a → ∀ (S : Λ → (V → Bool) → ℝ) (mS : Λ → ℝ) (L B : Λ → V → ℝ),
      (∀ α z, 0 ≤ L α z) → (∀ α z, 0 ≤ B α z) →
      -- (a) mark-count bound
      (∀ (θ σ : V → Bool),
        (∀ α, |mS α| ≤ a / 4 + ∑ z, L α z * Probe3LEVELS.ind (θ z = true)) →
        markCount H mR a S σ ≤
          16 * (dFunc H mR (uPrime a L θ) + dFunc H mR (uDPrime a S mS · σ))) ∧
      -- (b) supporting-slope one-sided flip bound for `D''`
      (∀ (σ : V → Bool),
        ∃ b : Λ → ℝ, (∀ α, 0 ≤ b α) ∧ ∑ α, b α ^ 2 = dFunc H mR (uDPrime a S mS · σ) ∧
          ∀ (σ' : V → Bool) (z : V), (∀ α, |S α σ - S α σ'| ≤ B α z) →
            max (dFunc H mR (uDPrime a S mS · σ) - dFunc H mR (uDPrime a S mS · σ')) 0 ≤
              (8 / a) * ∑ α, b α * B α z) ∧
      -- (c) coordinate Lipschitz bound for `D'`
      (∀ (θ : V → Bool) (z : V),
        |dFunc H mR (uPrime a L θ) - dFunc H mR (uPrime a L (SCProb.flipAt θ z))| ≤
          (16 / a) * ∑ α, L α z) ∧
      -- (d) monotonicity of `D'` in `θ`
      (∀ (θ₁ θ₂ : V → Bool), (∀ z, θ₁ z = true → θ₂ z = true) →
        dFunc H mR (uPrime a L θ₁) ≤ dFunc H mR (uPrime a L θ₂))

/-- **Node 3 (`n11_herbst_sep`)** — Herbst self-bounding via `(N10)`, sequential Bernoulli
domination, and Cauchy–Schwarz separation (`levels.md:170–181`). -/
def N11HerbstSepStmt (d : ℕ) : Prop :=
  N12AnnPostStmt d → N11DDecompStmt →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) →
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (H : SimpleGraph Λ) (mR : Λ → ℕ),
      (∀ α β, H.Adj α β → mR α = mR β) →
      ∀ (a t MB ML MD : ℝ), 0 < a → 0 < t → t ≤ 1 / 2 → 0 < MB → 0 < ML → 0 ≤ MD →
      ∀ (S ξ : Λ → (V → Bool) → ℝ) (c : Λ → V → (V → Bool) → ℝ) (L B : Λ → V → ℝ) (ε : Λ → ℝ),
        (∀ α z, 0 ≤ L α z) → (∀ α z, 0 ≤ B α z) → (∀ α, 0 ≤ ε α) →
        (∀ α σ, 0 < SCCutsPre.muC G d σ →
          S α σ = ∑ z, c α z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ α σ) →
        (∀ α z σ, c α z (SCProb.flipAt σ z) = c α z σ) →
        (∀ α z σ, 0 < SCCutsPre.muC G d σ → |c α z σ| ≤ L α z) →
        (∀ α σ, 0 < SCCutsPre.muC G d σ → |ξ α σ| ≤ ε α) →
        (∀ α z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
          |S α σ - S α (SCProb.flipAt σ z)| ≤ B α z) →
        (∀ α, ε α + lamc d * t * ∑ z, L α z ≤ a / 4) →
        (∀ y : Λ → ℝ, ∑ z, (∑ α, y α * B α z) ^ 2 ≤ MB ^ 2 * ∑ α, y α ^ 2) →
        (∀ z, ∑ α, L α z ≤ ML) →
        (∀ A ∈ indepSets G univ,
          piAnn G d t A (fun σ => dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ)) ≤ MD) →
        ∀ s : ℝ, 0 ≤ s →
          32 * s ≤ Real.log 2 * a / (16 * ML) →
          32 * s ≤ a ^ 2 / (128 * cN10 d * t ^ (-(bN10 d : ℤ)) * MB ^ 2) →
          Real.log (∑ σ, SCCutsPre.muC G d σ * Real.exp (s * markCount H mR a S σ)) ≤
            16 * s * (∑ θ, bernLaw V (2 * t) θ * dFunc H mR (uPrime a L θ)) + 32 * s * MD

open Classical in
/-- **Node 4 (`n11_piece_tour`)** — spanning-tree connected-set enumeration and piece decomposition
for `𝒟(u)` (`levels.md:183–185, 207`). -/
def N11PieceTourStmt : Prop :=
  -- (a) connected-set count through a root `α` in a bounded-degree graph
  (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (H : SimpleGraph Λ) [DecidableRel H.Adj] (Δ : ℕ),
    (∀ α, H.degree α ≤ Δ) → ∀ (α : Λ) (n : ℕ), 1 ≤ n →
      ((univ.filter (fun C : Finset Λ => isConn H C ∧ α ∈ C ∧ C.card = n)).card : ℝ) ≤
        (4 * ((Δ : ℝ) + 1)) ^ (2 * n)) ∧
  -- (b) pointwise piece decomposition of `𝒟(u)`
  (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (H : SimpleGraph Λ) (mR : Λ → ℕ),
    (∀ α β, H.Adj α β → mR α = mR β) → (∀ α, 1 ≤ mR α) →
    ∀ u : Λ → ℝ, (∀ α, 0 ≤ u α ∧ u α ≤ 1) →
      dFunc H mR u ≤ 16 * ∑ I ∈ univ.filter (IsGoodPiece H mR u), (I.card : ℝ))

/-- **Node 5 (`n11_tree_norm`)** — row `ℓ¹`, full-list column/`B`-norm, piece operator norms in a
common tree ball, and unretained-component operator norm (`levels.md:82, 175, 187, 211`). -/
def N11TreeNormStmt (d : ℕ) : Prop :=
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → ∀ (Ce ε : ℝ), 0 ≤ Ce → 0 < ε →
    ∃ (Crow Ccol Cop Cpc : ℝ), 0 ≤ Crow ∧ 0 ≤ Ccol ∧ 0 ≤ Cop ∧ 0 ≤ Cpc ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ), 1 ≤ l → ∀ (Zc : ℝ), 1 ≤ Zc →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (L : LabLevel V d Λ),
        LabLevelOK G d P C2t l Zc L →
        let Lm : Λ → V → ℝ := fun α z => Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z
        let Bm : Λ → V → ℝ := fun α z => Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z
        let cT : ℝ := P.ct / 2 * Real.log d - 2 * ε
        -- (1) row `ℓ¹` bounds
        (∀ α, ∑ z, Lm α z ≤ Crow * Real.exp (2 * ε * l)) ∧
        (∀ α, ∑ z, Bm α z ≤ Crow * Real.exp (2 * ε * l)) ∧
        -- (2) full-system column sum for `L` and operator norm for `B`
        (∀ z, ∑ α, Lm α z ≤ Ccol * Real.exp (2 * ε * l)) ∧
        (∀ y : Λ → ℝ, ∑ z, (∑ α, y α * Bm α z) ^ 2 ≤
          (Cop * Real.exp (2 * ε * l)) ^ 2 * ∑ α, y α ^ 2) ∧
        -- (3) piece operator norms on connected pieces `|I| ≤ m_I + 1`
        (∀ I : Finset Λ, isConn (L.prox G P.K0 l) I → (∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1) →
          (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Lm α z) ^ 2 ≤
            (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2) ∧
          (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
            (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2)) ∧
        -- (4) unretained-set `B` operator norm (fixed list, regular labels, all components `< m_R`)
        (∀ (j : ℕ) (I : Finset Λ),
          (∀ α ∈ I, L.lst α = j ∧ L.sh α = false ∧ (compOf (L.prox G P.K0 l) I α).card < L.mR P.c0 l α) →
          ∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
            ((P.Mslab : ℝ) * (Cpc * Real.exp (-cT * l)) ^ 2) * ∑ α ∈ I, y α ^ 2)

/-- **Node 6 (`n11_piece_tail`)** — tail bounds for `E_{2t}[D']` and `sup_A π_A[D'']` summed over
connected pieces (`levels.md:189–192`). -/
def N11PieceTailStmt (d : ℕ) : Prop :=
  N11PieceTourStmt → N11TreeNormStmt d →
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∀ (B0 δ : ℝ), 0 < B0 → 0 < δ → δ ≤ P.ct * Real.log d / (64 * ((bN10 d : ℝ) + 1)) →
      let ε := min (P.ct * Real.log d / 16) (δ / 4)
      ∀ (Ce : ℝ), 0 ≤ Ce →
        (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : SCCutsPre.Cut V d) (r : ℕ), 1 ≤ r →
            TreePairOK G d P.K P.ct P.C0 P.C1 r a T₁ T₂ →
            ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
              (∀ σ, 0 < SCCutsPre.muC G d σ →
                nestS G d a T₁ T₂ σ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
              (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
              (∀ z σ, 0 < SCCutsPre.muC G d σ →
                |cz z σ| ≤ Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2t * r) z) ∧
              (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * r) * xiW d T₁) ∧
              (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
                |nestS G d a T₁ T₂ σ - nestS G d a T₁ T₂ (SCProb.flipAt σ z)| ≤
                  Ce * Real.exp (ε * r) * qW d a T₁ T₂ z)) →
        ∃ (r0 : ℕ) (Ctail : ℝ), 1 ≤ r0 ∧ 0 ≤ Ctail ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ), r0 ≤ l → ∀ (Zc : ℝ), 1 ≤ Zc →
          ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (L : LabLevel V d Λ),
            LabLevelOK G d P C2t l Zc L →
            let a := Real.exp (-δ * l)
            let t := Real.exp (-8 * δ * l)
            let Lm : Λ → V → ℝ := fun α z => Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z
            let bd := Ctail * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs, (L.slabCnt j R : ℝ) * Real.exp (-B0 * R)
            (∑ θ, bernLaw V (2 * t) θ * dFunc (L.prox G P.K0 l) (L.mR P.c0 l) (uPrime a Lm θ)) ≤ bd ∧
            (∀ A ∈ indepSets G univ,
              piAnn G d t A (fun σ => dFunc (L.prox G P.K0 l) (L.mR P.c0 l)
                (uDPrime a (L.S G) (fun α => piAnn G d t A (L.S G α)) · σ)) ≤ bd)

open Classical in
/-- **Node 7 (`n13_weight_sum`)** — spanning-tree weight sum for `(N13)` (`levels.md:207`):
`∑_{S : RecItem} exp(-A * lev S * sz S) ≤ C_W * Zc`.
(Quick node, proved in `SCLevelsN1518N_n13_weight_sum.lean`.) -/
def N13WeightSumStmt (d : ℕ) : Prop :=
  N11PieceTourStmt →
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t →
    ∃ (A CW : ℝ), 0 ≤ A ∧ 0 ≤ CW ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (N1 r : ℕ), 1 ≤ N1 → ∀ (Zc : ℝ), 1 ≤ Zc →
      ∀ (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
        (Ls : ∀ l, LabLevel V d (Λ l)),
        (∀ l, N1 ≤ l → LabLevelOK G d P C2t l Zc (Ls l)) →
        ∑ S : RecItem G d P N1 r Λ Ls, Real.exp (-(A * recLev S * recItemSz S)) ≤ CW * Zc

/-- **Node 8 (`n14_prob`)** — `(N14)` unretained-mark probability bound via `(F10)(II)`
(`levels.md:209–213`, root `SCPositive.pos_nl_stmt`). -/
def N14ProbStmt (d : ℕ) : Prop :=
  N11TreeNormStmt d →
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ (r0 : ℕ) (c14 : ℝ), 1 ≤ r0 ∧ 0 < c14 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ), r0 ≤ l → ∀ (Zc : ℝ), 1 ≤ Zc →
        ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (L : LabLevel V d Λ),
          LabLevelOK G d P C2t l Zc L →
          ∀ (j : ℕ) (I : Finset Λ), (∀ α ∈ I, L.lst α = j) →
            ∑ σ, SCCutsPre.muC G d σ *
                ∏ α ∈ I, Probe3LEVELS.ind (isUnretained (L.prox G P.K0 l) (L.mR P.c0 l)
                  (Real.exp (-δ * l)) (L.S G) α σ) ≤
              Real.exp (-(Real.exp (c14 * l) * (I.card : ℝ)))

/-- **Target `LVN11Stmt`** (`levels.md:147–192`). -/
def LVN11Stmt (d : ℕ) : Prop :=
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ (B0 δ : ℝ), 0 < B0 → 0 < δ → δ ≤ δmax →
      ∃ (r0 : ℕ) (cs C11 : ℝ), 1 ≤ r0 ∧ 0 < cs ∧ 0 ≤ C11 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ), r0 ≤ l → ∀ (Zc : ℝ), 1 ≤ Zc →
        ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (L : LabLevel V d Λ),
          LabLevelOK G d P C2t l Zc L →
          ∀ s : ℝ, 0 ≤ s → s ≤ cs * Real.exp (-(b1N11 d : ℝ) * δ * l) →
            Real.log (∑ σ, SCCutsPre.muC G d σ *
                Real.exp (s * markCount (L.prox G P.K0 l) (L.mR P.c0 l)
                  (Real.exp (-δ * l)) (L.S G) σ)) ≤
              C11 * s * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs,
                (L.slabCnt j R : ℝ) * Real.exp (-B0 * R)

open Classical in
/-- **Target `LVN13Stmt`** (`levels.md:203–207`). -/
def LVN13Stmt (d : ℕ) : Prop :=
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ (r0 : ℕ) (C13 : ℝ), 1 ≤ r0 ∧ 0 ≤ C13 ∧
      ∀ (N1 : ℕ), r0 ≤ N1 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (Zc : ℝ), 1 ≤ Zc →
        ∀ (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
          (Ls : ∀ l, LabLevel V d (Λ l)),
          (∀ l, N1 ≤ l → LabLevelOK G d P C2t l Zc (Ls l)) →
          ∀ (r : ℕ), N1 ≤ r →
          ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
            ∑ σ, ν σ * recSz (recSet G P N1 r δ Λ Ls σ) +
                SCProb.entR ν (recSet G P N1 r δ Λ Ls) ≤
              C13 * Real.exp ((b2N13 d : ℝ) * δ * r) *
                (Zc + SCProb.kl ν (SCCutsPre.muC G d))

/-- **Target `LVN14Stmt`** (`levels.md:209–215`). -/
def LVN14Stmt (d : ℕ) : Prop :=
  ∀ (P : LabGeom) (C2t : ℕ), P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ c14 : ℝ, 0 < c14 ∧
      ∀ (Ccand bcand : ℝ) (m_lab : ℕ), 0 ≤ Ccand → 0 ≤ bcand → 1 ≤ m_lab →
        ∃ (r0 : ℕ) (C14 : ℝ), 1 ≤ r0 ∧ 0 ≤ C14 ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ d + 1) → ∀ (l : ℕ), r0 ≤ l → ∀ (Zc : ℝ), 1 ≤ Zc →
          ∀ {Λ χ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype χ] [DecidableEq χ]
            (L : LabLevel V d Λ) (lab : χ → Λ),
            LabLevelOK G d P C2t l Zc L →
            (∀ α : Λ, (univ.filter (fun x : χ => lab x = α)).card ≤ m_lab) →
            ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
              (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
              ∀ I : Finset χ, (I.card : ℝ) ≤ Ccand * Real.exp (bcand * l) * Zc →
                ∑ σ, ν σ * ∑ x ∈ I, Probe3LEVELS.ind
                    (isUnretained (L.prox G P.K0 l) (L.mR P.c0 l) (Real.exp (-δ * l))
                      (L.S G) (lab x) σ) ≤
                  C14 * Real.exp (-c14 * l) * (Zc + SCProb.kl ν (SCCutsPre.muC G d))

/-- **Target `LVN18Stmt`** (`levels.md:259–263`): the probabilistic `(N18)` bound at general
`(G, v, t, rp)`. -/
def LVN18Stmt (d : ℕ) : Prop :=
  ∀ (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ), 1 ≤ m_lab → P.Ok C2t →
    TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ (r0 : ℕ) (C18 : ℝ), 1 ≤ r0 ∧ 0 < C18 ∧
      ∀ (N1 : ℕ), r0 ≤ N1 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (t : ℕ), IsBackbone G v t →
        ∀ (rp : RowRep V d t rc.co rc.nR),
          RowRecAt G d t v rc P C2t m_lab N1 δ rp →
          ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) → ∀ (m₁ o₁ r : ℕ),
            ∑ σ, ν σ * ((((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧
                rp.short i = false ∧ ellC rp i σ ≤ r ∧ r < rp.F.R i)).card : ℕ) : ℝ) ≤
              C18 * Real.exp (C18 * r) *
                (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d))

/-- **Node 9 (`n15_low_bridge`)** — low levels `r < N₁` of `PerLevelN15` (`levels.md:233, 240`,
root `Probe3LEVELS.n15_low` + `low_level_const`). (Quick node, proved in
`SCLevelsN1518N_n15_low_bridge.lean`.) -/
def N15LowBridgeStmt (d : ℕ) : Prop :=
  LVN5Stmt d →
  ∀ (rc : RowCst) (N1 : ℕ) (κ : ℝ), 1 ≤ rc.Cm → 1 ≤ rc.Cp → 0 ≤ rc.mult → 0 ≤ κ →
    ∃ Clow : ℝ, 0 ≤ Clow ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (t : ℕ), IsBackbone G v t →
      ∀ (rp : RowRep V d t rc.co rc.nR),
        (∀ i ∈ rowsL rp, rp.F.pos i ≤ t) →
        (∀ m₁ o₁ p, ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁),
          Probe3LEVELS.ind (rp.F.pos i = p) ≤ rc.mult) →
        ∀ (m₁ o₁ r : ℕ), r < N1 →
          (∀ i ∈ winLongRows rp m₁ o₁, ∀ σ, r < rp.F.R i → r < ellC rp i σ) →
          ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
            ∑ σ, ν σ * ∑ i ∈ winLongRows rp m₁ o₁,
                (rowA G v rc.Cm rp.F r (ellC rp) i σ ^ 2 + |rowE G v t rc.Cm rc.Cp rp.F r i σ|) ≤
              Clow * Real.exp (-κ * r) * (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d))

/-- **Node 10 (`n18_from_n13`)** — `LVN18Stmt` from `LVN13Stmt` and `SCLevels.n18_count_of_record`
(`levels.md:259–263`). (Quick node, proved in `SCLevelsN1518N_n18_from_n13.lean`.) -/
def N18FromN13Stmt (d : ℕ) : Prop :=
  LVN13Stmt d → LVN18Stmt d

/-- **Node 11 (`n15_high_bridge`)** — high levels `r ≥ N₁` of `PerLevelN15` from `LVN15Stmt`,
`LVN13Stmt`, and `LVN14Stmt` (`levels.md:227–240`). (Quick node, proved in
`SCLevelsN1518N_n15_high_bridge.lean`.) Review round (P5): the v0 hypotheses `25 ≤ C₋`,
`48 C₋ + 1 ≤ C₊` are replaced by the weaker `CmCpOK d rc` (the `ε → 0` form of `kappa0_pos`). -/
def N15HighBridgeStmt (d : ℕ) : Prop :=
  LVN15Stmt d → LVN13Stmt d → LVN14Stmt d →
  ∀ (rc : RowCst) (P : LabGeom) (C2t m_lab : ℕ),
    CmCpOK d rc → 0 ≤ rc.mult → 1 ≤ m_lab →
    P.Ok C2t → TreeAt d P.K C2t P.ct P.C0 P.C1 →
    ∃ δmax : ℝ, 0 < δmax ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δmax →
      ∃ (N1min : ℕ) (Chi κ : ℝ), 1 ≤ N1min ∧ 0 < Chi ∧ 0 < κ ∧
      ∀ (N1 : ℕ), N1min ≤ N1 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (t : ℕ), IsBackbone G v t →
        ∀ (rp : RowRep V d t rc.co rc.nR),
          (∀ i ∈ rowsL rp, RowOK G d v t rc.K rc.Cadm rc.CB 1 rp.F i) →
          (∀ m₁ o₁ p, ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁),
            Probe3LEVELS.ind (rp.F.pos i = p) ≤ rc.mult) →
          RowRecAt G d t v rc P C2t m_lab N1 δ rp →
          ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
            (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
            ∀ (m₁ o₁ r : ℕ), N1 ≤ r →
              ∑ σ, ν σ * ∑ i ∈ winLongRows rp m₁ o₁,
                  (rowA G v rc.Cm rp.F r (ellC rp) i σ ^ 2 + |rowE G v t rc.Cm rc.Cp rp.F r i σ|) ≤
                Chi * Real.exp (-κ * r) * (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d))

/-- **The five open nodes** (review round P1): the strong/medium nodes 3, 4, 5, 6, 8, taken as one named
hypothesis by every target of `SCLevelsN1518.lean` (LOCAL_WORKFLOW §4c); statements verbatim above. -/
def OpenNodes (d : ℕ) : Prop :=
  N11HerbstSepStmt d ∧ N11PieceTourStmt ∧ N11TreeNormStmt d ∧ N11PieceTailStmt d ∧ N14ProbStmt d

end CritFPTAS.SCLevelsN1518
