import CritFPTAS.SCForestDefsNodes
import CritFPTAS.SCForestN_condE_path

/-!
# SC-FOREST [F11-CORE]: the sorry-free base of `core_of_f10` (obligation `scforest`, round 2)

**Origin.** This module is the round-1 partial node file `SCForestN_core_of_f10.lean` (2556 lines,
sha256 `a70d73d200598be42eb2af238ca02622c0aa91682e8e3ef1c258ae93283ca7bb`) with its last 34 lines
(the node theorem `N.core_of_f10`, whose body had three typed `sorry` holes, and its alias
`core_of_f10_proof`) removed. Every other line after the module docstring is **verbatim**
(definitions, sub-lemma propositions, proofs unchanged); only this module docstring is new. Split by
the round-2 planner (report `SCFOREST-design.md` §15) so that the open sub-statements `QBoundStmt`,
`MBoundStmt`, `SameBoundStmt` and the objects they mention live in a sorry-free module that
sub-node provers can import.

Source: forest.md §4, Proof of Proposition 4, up to "This proves the assertion for the full chord
sum".

## Contents (namespace `CritFPTAS.SCForest.N.core_of_f10_aux`; all sorry-free, round 1 prover)

* Parent-free objects: `Own`, `OneOwn`, `Aset`, `Rset`, `sv` (= `S_j`), `hv` (= `H_j`), `Dset`
  (= `D`), `OneIn`, `oneSum`, `Qv` (the defect of `D`), `IsOwnForest`, `oforest`, `IsFirst`, `Bv`
  (= `B_j(u)`), `Excl`, `rraw` (= `E_j` uncapped), `rrawL`, `obsPartL`, `sameSum`, `stepQ`; on words
  `Hf`, `Ef`, `Ylag`, `Yf`.
* Sub-lemma propositions `SStepStmt`, `QBoundStmt`, `MBoundStmt`, `BPartStmt`, `HBoundStmt`,
  `SameBoundStmt`, `ObsMultStmt`, `S0Stmt`.
* PROVED: the reduction `assembly` (`CoreStmt d` from (F10), [CORE-ALT] and the eight
  sub-propositions), [SSTEP] `sstep`, [S0] `s0`, [BPART] `bpart`, [HBOUND] `hbound`, [OBSMULT]
  `obsmult`, and the infrastructure (`exists_ownForest`, `oforest_spec`, `own_step`, `stepFacts`,
  `notD_eq`, `arm_spec`, `arm_step`, `arm_end`, `arm_own`, `own_mem_head`, `own_head`, `armList*`,
  `hRoute_spec`, `hRoute_inj`, `fullS_eq_sv`, the depth lemmas).

The three open sub-statements are round-2 nodes: [QBOUND] `N.qbound`, [MBOUND] `N.mbound`,
[SAME] `N.samebound` (report §15).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

namespace core_of_f10_aux

/-! ## Deterministic objects (generic graph) -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `x` is owned by the newest pivot `v_j` of `l = [v_j, …, v_0]`: it is rooted and its depth
dropped at the last step (every rooted vertex when `l = [v_0]`). -/
def Own (l : List V) (x : V) : Prop :=
  Rooted G l.toFinset x ∧ (l.tail = [] ∨ depth G l.toFinset x < depth G l.tail.toFinset x)

/-- Exactly one endpoint of `e` is owned by the newest pivot. -/
def OneOwn (l : List V) (e : Sym2 V) : Prop := ∃ x y, e = s(x, y) ∧ Own G l x ∧ ¬ Own G l y

open Classical in
/-- The rooted edges of `G` that are not spine edges of `l` (= `core_parent_A`). -/
noncomputable def Aset (l : List V) : Finset (Sym2 V) :=
  univ.filter (fun e => e ∈ G.edgeSet ∧ (∀ x ∈ e, Rooted G l.toFinset x) ∧ ¬ IsSpineEdge l e)

open Classical in
/-- The rooted vertices off `V(l)` (= `core_parent_R`). -/
noncomputable def Rset (l : List V) : Finset V :=
  univ.filter (fun x => Rooted G l.toFinset x ∧ x ∉ l.toFinset)

/-- **`S_j`, parent free** (forest.md §4: "the contribution subtracted for each vertex outside the
spine is `a^{2r_j(x)}`"). -/
noncomputable def sv (d : ℕ) (l : List V) : ℝ :=
  ∑ e ∈ Aset G l, edgeSign G l.toFinset d e -
    ∑ x ∈ Rset G l, (-(d : ℝ)⁻¹) ^ (2 * depth G l.toFinset x)

open Classical in
/-- **`H_j`, parent free**: `Σ w_j(e)` over the rooted non-spine edges with exactly one endpoint
owned by `v_j` (forest.md §4: "chords with one owner `v_j` and the other an earlier pivot"). -/
noncomputable def hv (d : ℕ) (l : List V) : ℝ :=
  ∑ e ∈ (Aset G l).filter (OneOwn G l), edgeSign G l.toFinset d e

open Classical in
/-- **`D = {x : r_{j+1}(x) = r_j(x) − 1}`** for the step from `l` to `u :: l`. -/
noncomputable def Dset (l : List V) (u : V) : Finset V :=
  univ.filter (fun x => Rooted G l.toFinset x ∧
    depth G (u :: l).toFinset x + 1 = depth G l.toFinset x)

/-- Exactly one endpoint in `D`. -/
def OneIn (D : Finset V) (e : Sym2 V) : Prop := ∃ x y, e = s(x, y) ∧ x ∈ D ∧ y ∉ D

open Classical in
/-- `Σ w_j(e)` over the edges of `A_{j+1}` with exactly one endpoint in `D`
(`H_{j+1} = −d · oneSum`). -/
noncomputable def oneSum (d : ℕ) (l : List V) (u : V) : ℝ :=
  ∑ e ∈ (Aset G (u :: l)).filter (OneIn (Dset G l u)), edgeSign G l.toFinset d e

open Classical in
/-- **The defect `Q_j` of `D`**: edges of `A_j` inside `D` minus the vertices of `D ∖ {u}`. -/
noncomputable def Qv (d : ℕ) (l : List V) (u : V) : ℝ :=
  ∑ e ∈ (Aset G l).filter (fun e => ∀ x ∈ e, x ∈ Dset G l u), edgeSign G l.toFinset d e -
    ∑ x ∈ (Dset G l u).erase u, (-(d : ℝ)⁻¹) ^ (2 * depth G l.toFinset x)

/-- A breadth-first forest from `V(l)` in which a parent has the owner class of its child
(forest.md §4: "The owner of a vertex is the first pivot reached on the parent path"). -/
def IsOwnForest (l : List V) (par : V → Option V) : Prop :=
  IsBFSForest G l.toFinset par ∧ ∀ x y, par x = some y → (Own G l x ↔ Own G l y)

open Classical in
/-- A fixed forest consistent with `Own` (exists for live paths: [OWNF]). -/
noncomputable def oforest (l : List V) : V → Option V :=
  if h : ∃ par, IsOwnForest G l par then h.choose else fun _ => none

/-- **First step `u` of the route of `e`** (forest.md §4: "Trace such a chord from `v_j`, along its
arm, over the chord, then along the other arm to its owner. Partition this sum into `B_j(u)` by the
first step `u` on the route. For an arm of length zero this step crosses the chord."). -/
def IsFirst (l : List V) (par : V → Option V) (u : V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ Own G l x ∧ ¬ Own G l y ∧
    ((x ∈ l.toFinset ∧ y = u) ∨
      (x ∉ l.toFinset ∧ armAt G l.toFinset par x (depth G l.toFinset x - 1) = u))

open Classical in
/-- **`B_j(u)`**. -/
noncomputable def Bv (d : ℕ) (l : List V) (u : V) : ℝ :=
  ∑ e ∈ (Aset G l).filter (IsFirst G l (oforest G l) u), edgeSign G l.toFinset d e

open Classical in
/-- **The excluded affected chords** (forest.md §4: "Call an old chord affected if some endpoint is
in `D`. Exclude from the next calculation affected chords that are obstructed in the sense of (F10)
or that have the same owner at both ends."). -/
noncomputable def Excl (l : List V) (u : V) : Finset (Sym2 V) :=
  (fullChords G l (oforest G l)).filter (fun e => (∃ x ∈ e, x ∈ Dset G l u) ∧
    (Obstructed G l (oforest G l) e ∨ ∀ x ∈ e, Own G l x))

/-- **`E_j` before capping**: "Let `E_j` be the sum of their absolute weights." -/
noncomputable def rraw (d : ℕ) (l : List V) (u : V) : ℝ :=
  ∑ e ∈ Excl G l u, |edgeSign G l.toFinset d e|

/-- `E_j` read on the list of the next prefix `u :: l`. -/
noncomputable def rrawL (d : ℕ) : List V → ℝ
  | u :: l => rraw G d l u
  | [] => 0

open Classical in
/-- The obstructed part of `E_j`, read on `u :: l`. -/
noncomputable def obsPartL (d : ℕ) : List V → ℝ
  | u :: l => ∑ e ∈ (Excl G l u).filter (Obstructed G l (oforest G l)), |edgeSign G l.toFinset d e|
  | [] => 0

open Classical in
/-- All chords of `oforest l` owned at both ends by `v_j` (a bound for the same-owner part of
`E_j`). -/
noncomputable def sameSum (d : ℕ) (l : List V) : ℝ :=
  ∑ e ∈ (fullChords G l (oforest G l)).filter (fun e => ∀ x ∈ e, Own G l x),
    |edgeSign G l.toFinset d e|

/-- `Q_j` read on `u :: l`. -/
noncomputable def stepQ (d : ℕ) : List V → ℝ
  | u :: l => Qv G d l u
  | [] => 0

end graph

/-! ## Objects on words -/

section word

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- `H_j` on the bare walk (`0` off bare-live words). -/
noncomputable def Hf : Fn d := fun t w => if P.bareLiveP t w then hv P.GS d (barePath P w) else 0

open Classical in
/-- `E_j` on the bare walk, read on the prefix of length `j + 1` (forest.md §4: "At the failed step
set `E_j = 1`"), capped at `1`. -/
noncomputable def Ef : Fn d
  | 0, _ => 0
  | t + 1, w => if P.bareLiveP t (Fin.tail w) then
      (if P.bareLiveP (t + 1) w then min 1 (rrawL P.GS d (barePath P w)) else 1) else 0

/-- The weighted first-repeat family `Σ_a d^{-a} 1{I = s + a}` (forest.md §1, first family of
forecasts, "summation with `d^{-a}`"). -/
noncomputable def Ylag : ℕ → Fn d := fun s t w =>
  ∑ a ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ a * lagIInd P a s t w

/-- Its forecasts at the horizon `|V|`. -/
noncomputable def Yf : Fn d := fcast (Fintype.card V) (Ylag P)

end word

/-! ## The sub-lemmas (propositions) -/

/-- **[SSTEP] (F12), second line, exact** (forest.md §4: "On live steps (F12) yields
`S_{j+1}−S_j=((d+1)/d)H_{j+1}+O(E_j)`"), with `H_{j+1} = −d·Σ_{|e∩D|=1} w_j(e)` (first line of
(F12): "`H_{j+1}=−dB_j(u)+O(E_j)`"). Deterministic. -/
def SStepStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v u : V) (l : List V),
    u ∉ v :: l → G.Adj u v →
      sv G d (u :: v :: l) - sv G d (v :: l) =
          ((d : ℝ) + 1) / d * hv G d (u :: v :: l) + ((d : ℝ) ^ 2 - 1) * Qv G d (v :: l) u ∧
        hv G d (u :: v :: l) = -(d : ℝ) * oneSum G d (v :: l) u

/-- **[QBOUND]** The defect of `D` is paid by the excluded affected chords (forest.md §4: "The set
`D` is closed under taking old descendants off the spine … A changed parent at `x≠u` occurs
precisely at the top of a component of `D` in the old tree … `xy` was a chord"). Deterministic. -/
def QBoundStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v u : V) (l : List V),
    (v :: l).Nodup → (v :: l).IsChain G.Adj → u ∉ v :: l → G.Adj u v →
      |Qv G d (v :: l) u| ≤ rraw G d (v :: l) u

/-- **[MBOUND] (F12), first line** (forest.md §4: "These swaps and the unchanged chords give a
bijection between old and new chords … a nonexcluded affected chord … contributes to `B_j(u)` …
a nonexcluded swapped chord contributes to `B_j(u)`"). Deterministic. -/
def MBoundStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v u : V) (l : List V),
    (v :: l).Nodup → (v :: l).IsChain G.Adj → u ∉ v :: l → G.Adj u v →
      |oneSum G d (v :: l) u - Bv G d (v :: l) u| ≤ 2 * rraw G d (v :: l) u

/-- **[BPART]** `Σ_u B_j(u) = H_j`, the first steps being the slot contents (forest.md §4:
"Partition this sum into `B_j(u)` by the first step `u` on the route … with `B_j=0` on missing
slots"). -/
def BPartStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (bs : BareState V), P.bareRun w = some bs →
      ∑ s : Fin d, (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) =
        hv P.GS d (barePath P w)

open Classical in
/-- **[HBOUND]** `Σ|w_j(e)| ≤ 1` over the edges of `H_j` (forest.md §4: "All the routes
contributing to `H_j` give disjoint future first-repeat events under the bare law … Thus
`Σ_u|B_j(u)|≤1`"). From [EAR-TRAJ] (i). -/
def HBoundStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    P.bareLiveP t w →
      ∑ e ∈ (Aset P.GS (barePath P w)).filter (OneOwn P.GS (barePath P w)),
        |edgeSign P.GS (barePath P w).toFinset d e| ≤ 1

/-- **[SAME]** The same-owner chords are paid by the weighted first-repeat forecasts (forest.md §4:
"For all the same-owner terms, the weighted repeat argument preceding (F9) works without summing
over depths"; §1: "The mass `d^{-m}` times `d^{-a}` therefore pays a fixed multiple of the desired
`d^{-2min(r(x),r(y))}`"). From [EAR-TRAJ] (ii). -/
def SameBoundStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    P.bareLiveP t w → sameSum P.GS d (barePath P w) ≤ 2 * Yf P t w

/-- **[OBSMULT]** The obstructed terms of `Σ_j E_j` are paid by (F10) (forest.md §4: "For any fixed
old edge and depth `r`, at most two live steps can count it in `E_j`, since the sum of endpoint
depths is `2r` or `2r+1` and strictly decreases when affected. Thus (F10) pays for the obstructed
terms."). Deterministic; `L = P_t`, the step `j → j+1` is read on `L.drop (t − 1 − j)`. -/
def ObsMultStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : List V),
    L.Nodup → L.IsChain G.Adj →
      ∑ j ∈ range (L.length - 1), obsPartL G d (L.drop (L.length - 2 - j)) ≤ 2 * obsSum G d L

/-- **[S0]** (forest.md §4: "All terms of `S_0` together cost a constant by counting the vertices at
each depth"). -/
def S0Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
    |sv P.GS d [P.root]| ≤ C


/-! ## `fullS = sv` (a copy of the proof of [CORE-PARENT] `core_parent_sum`) -/

section cp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : List V}

lemma mem_Rset {x : V} : x ∈ Rset G l ↔ Rooted G l.toFinset x ∧ x ∉ l.toFinset := by
  simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_Aset {e : Sym2 V} :
    e ∈ Aset G l ↔ e ∈ G.edgeSet ∧ (∀ x ∈ e, Rooted G l.toFinset x) ∧ ¬ IsSpineEdge l e := by
  simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The forest edge `{x, par x}`. -/
def fe (par : V → Option V) (x : V) : Sym2 V := s(x, (par x).getD x)

lemma par_of_mem {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) {x : V}
    (hx : x ∈ Rset G l) :
    ∃ y, par x = some y ∧ G.Adj x y ∧ depth G l.toFinset y + 1 = depth G l.toFinset x :=
  (hpar x).1 (mem_Rset.1 hx)

lemma mem_Rset_of_some {par : V → Option V} (hpar : IsBFSForest G l.toFinset par)
    {x y : V} (h : par x = some y) : x ∈ Rset G l := by
  rw [mem_Rset]
  by_contra hc
  have hor : x ∈ l.toFinset ∨ ¬ Rooted G l.toFinset x := by
    rcases not_and_or.1 hc with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (not_not.1 h1)
  rw [(hpar x).2 hor] at h
  exact absurd h (by simp)

lemma fe_eq {par : V → Option V} {x y : V} (h : par x = some y) : fe par x = s(x, y) := by
  simp [fe, h]

lemma forest_iff {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) (e : Sym2 V) :
    IsForestEdge par e ↔ e ∈ (Rset G l).image (fe par) := by
  constructor
  · rintro ⟨x, y, rfl, h⟩
    exact Finset.mem_image.2 ⟨x, mem_Rset_of_some hpar h, fe_eq h⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨y, hy, -, -⟩ := par_of_mem hpar hx
    exact ⟨x, y, fe_eq hy, hy⟩

variable (l) in
lemma not_spine {x y : V} (hx : x ∉ l.toFinset) : ¬ IsSpineEdge l s(x, y) := by
  rintro ⟨a, b, hab, hinf⟩
  have hxe : x ∈ s(a, b) := by rw [← hab]; exact Sym2.mem_mk_left x y
  have hsub := hinf.subset
  rcases Sym2.mem_iff.1 hxe with rfl | rfl
  · exact hx (List.mem_toFinset.2 (hsub (by simp)))
  · exact hx (List.mem_toFinset.2 (hsub (by simp)))

lemma image_sub {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    (Rset G l).image (fe par) ⊆ Aset G l := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨y, hy, hadj, -⟩ := par_of_mem hpar hx
  obtain ⟨⟨i, hi, hreach⟩, hxl⟩ := mem_Rset.1 hx
  rw [fe_eq hy, mem_Aset]
  refine ⟨(SimpleGraph.mem_edgeSet G).2 hadj, ?_, not_spine l hxl⟩
  intro z hz
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  · exact ⟨i, hi, hreach⟩
  · exact ⟨i, hi, hadj.symm.reachable.trans hreach⟩

lemma fullChords_eq {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    fullChords G l par = Aset G l \ (Rset G l).image (fe par) := by
  ext e
  rw [Finset.mem_sdiff, ← forest_iff hpar e, mem_Aset]
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma fe_injOn {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    Set.InjOn (fe par) (Rset G l : Set V) := by
  intro x hx x' hx' hxx
  obtain ⟨y, hy, -, hdy⟩ := par_of_mem hpar (Finset.mem_coe.1 hx)
  obtain ⟨y', hy', -, hdy'⟩ := par_of_mem hpar (Finset.mem_coe.1 hx')
  rw [fe_eq hy, fe_eq hy'] at hxx
  rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · subst h1; subst h2; omega

lemma fe_edgeSign {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) (d : ℕ)
    {x : V} (hx : x ∈ Rset G l) :
    edgeSign G l.toFinset d (fe par x) = (-(d : ℝ)⁻¹) ^ (2 * depth G l.toFinset x) := by
  obtain ⟨y, hy, -, hdy⟩ := par_of_mem hpar hx
  rw [fe_eq hy]
  simp only [edgeSign, Sym2.lift_mk]
  congr 1
  omega

/-- `fullS = sv` for every breadth-first forest (`core_parent_sum`). -/
theorem fullS_eq_sv {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) (d : ℕ) :
    fullS G d l par = sv G d l := by
  rw [sv, ← Finset.sum_sdiff (f := edgeSign G l.toFinset d) (image_sub hpar),
    Finset.sum_image (fe_injOn hpar), ← fullChords_eq hpar,
    Finset.sum_congr rfl fun x hx => fe_edgeSign hpar d hx]
  unfold fullS
  ring

end cp

/-! ## Plumbing on words -/

section plumbing

open DeletionTree

variable {d : ℕ}

/-- A function of the selected slot has letter average `d⁻¹ Σ_s g s`. -/
theorem avgL_slot (hd : 1 ≤ d) (g : Fin d → ℝ) :
    avgL (fun ℓ : Letter d => g (ℓ.1 ℓ.2)) = (d : ℝ)⁻¹ * ∑ s, g s := by
  rw [am_avgL_eq]
  have h : ∀ π : Equiv.Perm (Fin d), ∑ i, g (π i) = ∑ s, g s := fun π => Equiv.sum_comp π g
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast
  field_simp

variable {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)

lemma barePath_succ {t : ℕ} (w : Word d (t + 1)) (bs : BareState V) (h : P.bareRun w = some bs) :
    barePath P w = bs.cur :: barePath P (Fin.tail w) := by
  simp only [barePath, h]

lemma barePath_succ_none {t : ℕ} (w : Word d (t + 1)) (h : P.bareRun w = none) :
    barePath P w = [] := by
  simp only [barePath, h]

lemma barePath_ext_congr {t : ℕ} (w : Word d t) {ℓ ℓ' : Letter d} (h : ℓ.1 ℓ.2 = ℓ'.1 ℓ'.2) :
    barePath P (ext w ℓ) = barePath P (ext w ℓ') := by
  have hr := P.bareRun_slot w h
  cases h' : P.bareRun (ext w ℓ') with
  | none => rw [barePath_succ_none P _ (hr.trans h'), barePath_succ_none P _ h']
  | some bs => rw [barePath_succ P _ bs (hr.trans h'), barePath_succ P _ bs h']; rfl

lemma slot_one (ℓ : Letter d) :
    ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2).1 ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2).2 = ℓ.1 ℓ.2 := by
  simp

lemma Hf_slot {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    Hf P (t + 1) (ext w ℓ) = Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2)) := by
  have h := (slot_one ℓ).symm
  have hr := P.bareRun_slot w h
  have hp := barePath_ext_congr P w h
  unfold Hf DirectedProblem.bareLiveP
  rw [hr, hp]

lemma Ef_slot {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    Ef P (t + 1) (ext w ℓ) = Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2)) := by
  have h := (slot_one ℓ).symm
  have hr := P.bareRun_slot w h
  have hp := barePath_ext_congr P w h
  have hl : P.bareLiveP (t + 1) (ext w ℓ) =
      P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2)) := by
    show ((P.bareRun (ext w ℓ)).isSome = true) =
      ((P.bareRun (ext w ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2))).isSome = true)
    rw [hr]
  have ht : Fin.tail (ext w ℓ) = Fin.tail (ext w ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2)) := by
    simp [ext]
  simp only [Ef]
  rw [hl, hp, ht]

lemma rraw_nonneg (G : SimpleGraph V) (l : List V) (u : V) : 0 ≤ rraw G d l u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma rrawL_nonneg (G : SimpleGraph V) : ∀ m : List V, 0 ≤ rrawL G d m
  | u :: l => rraw_nonneg G l u
  | [] => le_rfl

lemma Ef_bounds (hd : 2 ≤ d) : ∀ t (w : Word d t), 0 ≤ Ef P t w ∧ Ef P t w ≤ 3 * d + 1
  | 0, _ => by simp only [Ef]; constructor <;> positivity
  | t + 1, w => by
    have h1 : (1 : ℝ) ≤ 3 * d + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    simp only [Ef]
    split_ifs
    · exact ⟨le_min zero_le_one (rrawL_nonneg P.GS _), (min_le_left _ _).trans h1⟩
    · exact ⟨zero_le_one, h1⟩
    · exact ⟨le_rfl, by positivity⟩

/-- `|hv| ≤ 1` on bare-live words. -/
lemma hv_abs (hH : HBoundStmt d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) : |hv P.GS d (barePath P w)| ≤ 1 :=
  (Finset.abs_sum_le_sum_abs _ _).trans (hH P w hw)

lemma Hf_abs (hH : HBoundStmt d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (t : ℕ) (w : Word d t) : |Hf P t w| ≤ 1 := by
  unfold Hf
  split_ifs with h
  · exact hv_abs hH P w h
  · simp

lemma Hf_dead (t : ℕ) (w : Word d t) (h : ¬ P.bareLiveP t w) : Hf P t w = 0 := by
  unfold Hf; rw [if_neg h]

open Classical in
/-- `|B_j(u)| ≤ 1`. -/
lemma Bv_abs (hH : HBoundStmt d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (u : V) :
    |Bv P.GS d (barePath P w) u| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hH P w hw))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  obtain ⟨x, y, hxy, hx, hy, -⟩ := he.2
  exact ⟨he.1, x, y, hxy, hx, hy⟩

/-- A bare-live word has length `< |S|`. -/
lemma live_lt_card {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) : t < P.S.card := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, hlen, -, hvis, -⟩ := bare_path_mass_spec P w bs hbs
  have hsub : (barePath P w).toFinset ⊆ P.S := fun x hx =>
    (P.bdc_inv w bs hbs).2 ((hvis x).2 (List.mem_toFinset.1 hx))
  have hc' := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hlive.2.1, hlen] at hc'
  omega

end plumbing

/-! ## The martingale row (F13, first inequality) -/

section mart

open DeletionTree

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)

lemma bareStep_none (bs : BareState V) {s : Fin d} (h : P.slots bs.cur bs.pred s = none) :
    P.bareStep bs ((1 : Equiv.Perm (Fin d)), s) = none := by
  unfold DirectedProblem.bareStep
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [h]

lemma bareStep_some (bs : BareState V) {s : Fin d} {u : V} (h : P.slots bs.cur bs.pred s = some u) :
    P.bareStep bs ((1 : Equiv.Perm (Fin d)), s) =
      if u ∈ P.S ∧ u ∉ bs.visited then some ⟨insert u bs.visited, u, some bs.cur⟩ else none := by
  unfold DirectedProblem.bareStep
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [h]

end mart

open Classical in
/-- **(F13), first inequality** (forest.md §4: "Use the first line of (F12), now also valid at
failure … `|H_j+𝔼_jH_{j+1}|≤Ce_j` … Here `u` is the uniformly sampled slot"): from [SSTEP] (second
conjunct), [MBOUND], [BPART], [HBOUND] and the uniform slot law. -/
theorem mart_row {d : ℕ} (hd : 2 ≤ d) (hSS : SStepStmt d) (hM : MBoundStmt d) (hB : BPartStmt d)
    (hH : HBoundStmt d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (t : ℕ) (w : Word d t) (hw : P.bareLiveP t w) :
    |Hf P t w + condE (Hf P) 1 t w| ≤ (3 * d + 1) * condE (Ef P) 1 t w := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc1 : condE (Hf P) 1 t w =
      (d : ℝ)⁻¹ * ∑ s, Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
    simp only [condE]
    rw [show (fun ℓ => Hf P (t + 1) (ext w ℓ)) = fun ℓ : Letter d =>
      (fun s => Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s))) (ℓ.1 ℓ.2) from
      funext fun ℓ => Hf_slot P w ℓ]
    exact avgL_slot hd1 (fun s => Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)))
  have hc2 : condE (Ef P) 1 t w =
      (d : ℝ)⁻¹ * ∑ s, Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
    simp only [condE]
    rw [show (fun ℓ => Ef P (t + 1) (ext w ℓ)) = fun ℓ : Letter d =>
      (fun s => Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s))) (ℓ.1 ℓ.2) from
      funext fun ℓ => Ef_slot P w ℓ]
    exact avgL_slot hd1 (fun s => Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)))
  have hHt : Hf P t w = ∑ s : Fin d,
      (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) := by
    rw [Hf, if_pos hw]; exact (hB P w bs hbs).symm
  obtain ⟨hlv, -, hhead, hvis, -, -⟩ := bare_path_mass_spec P w bs hbs
  obtain ⟨l', hl'⟩ : ∃ l', barePath P w = bs.cur :: l' := by
    cases h : barePath P w with
    | nil => rw [h] at hhead; simp at hhead
    | cons a l' => rw [h] at hhead; simp at hhead; exact ⟨l', by rw [hhead]⟩
  have hcS := P.bdc_inv w bs hbs
  have hslot : ∀ s : Fin d,
      |(d : ℝ) * (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) +
          Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s))| ≤
        (3 * d + 1) * Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
    intro s
    have hℓ : P.bareRun (ext w ((1 : Equiv.Perm (Fin d)), s)) =
        P.bareStep bs ((1 : Equiv.Perm (Fin d)), s) := by rw [P.bareRun_ext, hbs]; rfl
    have he_def : Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) =
        if P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) then
          min 1 (rrawL P.GS d (barePath P (ext w ((1 : Equiv.Perm (Fin d)), s)))) else 1 := by
      simp only [Ef]
      rw [if_pos (by simpa [ext] using hw)]
    have hg_def : Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) =
        if P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) then
          hv P.GS d (barePath P (ext w ((1 : Equiv.Perm (Fin d)), s))) else 0 := rfl
    have h31 : (1 : ℝ) ≤ 3 * d + 1 := by linarith
    cases hslt : P.slots bs.cur bs.pred s with
    | none =>
      have hdead : ¬ P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
        show ¬ (P.bareRun _).isSome = true
        rw [hℓ, bareStep_none P bs hslt]; simp
      rw [hg_def, he_def, if_neg hdead, if_neg hdead]
      simp only [Option.elim, mul_zero, add_zero, abs_zero, mul_one]
      linarith
    | some u =>
      simp only [Option.elim]
      by_cases hu : u ∈ P.S ∧ u ∉ bs.visited
      · have hstep := bareStep_some P bs hslt
        rw [if_pos hu] at hstep
        have hlive : P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
          show (P.bareRun _).isSome = true
          rw [hℓ, hstep]; rfl
        have hpath : barePath P (ext w ((1 : Equiv.Perm (Fin d)), s)) = u :: bs.cur :: l' := by
          rw [barePath_succ P _ _ (hℓ.trans hstep)]
          simp only [ext, Fin.tail_cons]
          rw [hl']
        have huL : u ∉ bs.cur :: l' := by
          rw [← hl']; intro h; exact hu.2 ((hvis u).2 h)
        have hadj : P.GS.Adj u bs.cur :=
          ⟨(P.slot_adj _ _ _ _ hslt).1.symm, hu.1, hcS.2 hcS.1⟩
        have hnod : (bs.cur :: l').Nodup := hl' ▸ hlv.2.1
        have hch : (bs.cur :: l').IsChain P.GS.Adj := hl' ▸ hlv.2.2
        obtain ⟨-, hHs⟩ := hSS P.GS bs.cur u l' huL hadj
        have hMb := hM P.GS bs.cur u l' hnod hch huL hadj
        have hBa := Bv_abs hH P w hw u
        have hHa : |hv P.GS d (u :: bs.cur :: l')| ≤ 1 := by
          rw [← hpath]; exact hv_abs hH P _ hlive
        rw [hg_def, he_def, if_pos hlive, if_pos hlive, hpath]
        simp only [rrawL]
        rw [hl'] at hBa ⊢
        have hR0 := rraw_nonneg P.GS (bs.cur :: l') u (d := d)
        have e1 : (d : ℝ) * Bv P.GS d (bs.cur :: l') u + hv P.GS d (u :: bs.cur :: l') =
            (d : ℝ) * (Bv P.GS d (bs.cur :: l') u - oneSum P.GS d (bs.cur :: l') u) := by
          rw [hHs]; ring
        have b1 : |(d : ℝ) * Bv P.GS d (bs.cur :: l') u + hv P.GS d (u :: bs.cur :: l')| ≤
            2 * d * rraw P.GS d (bs.cur :: l') u := by
          rw [e1, abs_mul, abs_of_pos hd0, abs_sub_comm]
          nlinarith
        have b2 : |(d : ℝ) * Bv P.GS d (bs.cur :: l') u + hv P.GS d (u :: bs.cur :: l')| ≤
            d + 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hd0]
          nlinarith
        rcases le_total (rraw P.GS d (bs.cur :: l') u) 1 with h | h
        · rw [min_eq_right h]; nlinarith
        · rw [min_eq_left h]; nlinarith
      · have hstep := bareStep_some P bs hslt
        rw [if_neg hu] at hstep
        have hdead : ¬ P.bareLiveP (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) := by
          show ¬ (P.bareRun _).isSome = true
          rw [hℓ, hstep]; simp
        rw [hg_def, he_def, if_neg hdead, if_neg hdead]
        have hBa := Bv_abs hH P w hw u
        rw [add_zero, mul_one, abs_mul, abs_of_pos hd0]
        nlinarith
  rw [hHt, hc1, hc2]
  have hsplit : ∑ s : Fin d, (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) +
      (d : ℝ)⁻¹ * ∑ s, Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) =
      (d : ℝ)⁻¹ * ∑ s : Fin d, ((d : ℝ) *
        (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) +
          Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hd0.ne',
      one_mul]
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hd0)]
  calc (d : ℝ)⁻¹ * |∑ s : Fin d, ((d : ℝ) *
        (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d (barePath P w) u) +
          Hf P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)))|
      ≤ (d : ℝ)⁻¹ * ∑ s : Fin d, (3 * d + 1) * Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => hslot s)) (inv_nonneg.2 hd0.le)
    _ = (3 * d + 1) * ((d : ℝ)⁻¹ * ∑ s, Ef P (t + 1) (ext w ((1 : Equiv.Perm (Fin d)), s))) := by
        rw [← Finset.mul_sum]; ring

/-! ## Prefixes, the forecast charge and the telescoping -/

section asm

open DeletionTree

variable {d : ℕ}

lemma live_wpre {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u → ∀ j (hj : j ≤ t), P.bareLiveP j (wpre u j hj)
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [barePath_wpre_self]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [barePath_wpre_tail u j hj (by omega)]
      exact live_wpre P (Fin.tail u) (barePath_wpre_tail_live P u hu) j (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [barePath_wpre_self]; exact hu

lemma drop_cons2 {α : Type*} (L : List α) (k : ℕ) (h : k + 2 ≤ L.length) :
    ∃ a b rest, L.drop k = a :: b :: rest ∧ L.drop (k + 1) = b :: rest := by
  refine ⟨L[k], L[k + 1], L.drop (k + 2), ?_, ?_⟩
  · rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  · rw [List.drop_eq_getElem_cons (by omega)]

open Classical in
lemma cumSum_eq_sum (live : LiveP d) (a : Fn d) : ∀ (N : ℕ) (w : Word d N),
    cumSum live a N w = ∑ s ∈ range N, preVal (fun s u => if live s u then a s u else 0) w s
  | 0, w => by simp [cumSum]
  | N + 1, w => by
    rw [Finset.sum_range_succ]
    have ih := cumSum_eq_sum live a N (Fin.tail w)
    have e1 : ∀ s ∈ range N, preVal (fun s u => if live s u then a s u else 0) w s =
        preVal (fun s u => if live s u then a s u else 0) (Fin.tail w) s := fun s hs => by
      have hs' : s ≤ N := le_of_lt (mem_range.1 hs)
      unfold preVal
      rw [dif_pos (show s ≤ N + 1 by omega), dif_pos hs', barePath_wpre_tail w s _ hs']
    have e2 : preVal (fun s u => if live s u then a s u else 0) w N =
        if live N (Fin.tail w) then a N (Fin.tail w) else 0 := by
      unfold preVal
      rw [dif_pos (show N ≤ N + 1 by omega), barePath_wpre_tail w N _ le_rfl, barePath_wpre_self]
    rw [Finset.sum_congr rfl e1, ← ih, e2]
    rfl

lemma geom_le_two (hd : 2 ≤ d) (m : ℕ) : ∑ a ∈ range m, ((d : ℝ)⁻¹) ^ a ≤ 2 := by
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hx1 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have h := geom_sum_mul ((d : ℝ)⁻¹) m
  have hp := pow_nonneg hx0 m
  have hs : 0 ≤ ∑ a ∈ range m, ((d : ℝ)⁻¹) ^ a := Finset.sum_nonneg fun a _ => pow_nonneg hx0 a
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)

lemma lagIInd_nonneg (a j t : ℕ) (w : Word d t) : 0 ≤ lagIInd P a j t w := by
  unfold lagIInd
  split
  · split_ifs <;> norm_num
  · exact le_rfl

lemma Ylag_nonneg (s t : ℕ) (w : Word d t) : 0 ≤ Ylag P s t w :=
  Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) a)
    (lagIInd_nonneg P a s t w)

lemma Yf_nonneg (t : ℕ) (w : Word d t) : 0 ≤ Yf P t w :=
  fcast_nonneg _ _ (Ylag_nonneg P) t w

/-- The weighted first-repeat forecasts have cost norm `≤ 2` (forest.md §1: "on each realized path
each event can occur for at most one `j`, so both norms are at most one"; summed with `d^{-a}`). -/
lemma Yf_unifRem (hd : 2 ≤ d) : UnifRem P.bareLiveP (Yf P) 2 := by
  refine fcast_unifRem hd P.bareLiveP (Fintype.card V) (Ylag P) (Ylag_nonneg P) (by norm_num) ?_
  intro w
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ s ∈ range (Fintype.card V), Ylag P s (Fintype.card V) w
      = ∑ a ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ a *
          ∑ s ∈ range (Fintype.card V), lagIInd P a s (Fintype.card V) w := by
        unfold Ylag; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ a * 1 :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (lagI_count P a _ w) (pow_nonneg hx0 a)
    _ ≤ 2 := by simp only [mul_one]; exact geom_le_two hd _

end asm

section asm2

variable {d : ℕ}

lemma rrawL_le_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V)
    (l : List V) : rrawL G d (u :: l) ≤ obsPartL G d (u :: l) + sameSum G d l := by
  classical
  simp only [rrawL, obsPartL, rraw, sameSum]
  rw [← Finset.sum_filter_add_sum_filter_not (Excl G l u) (Obstructed G l (oforest G l))]
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _)
  intro e he
  simp only [Excl, Finset.mem_filter] at he ⊢
  exact ⟨he.1.1, he.1.2.2.resolve_left he.2⟩

/-- One step of the telescoping: [SSTEP] and [QBOUND] at `L.drop k = u :: v :: rest`. -/
lemma step_decomp (hSS : SStepStmt d) (hQ : QBoundStmt d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : List V) (hN : L.Nodup) (hC : L.IsChain G.Adj) (k : ℕ)
    (hk : k + 2 ≤ L.length) :
    sv G d (L.drop k) - sv G d (L.drop (k + 1)) =
        ((d : ℝ) + 1) / d * hv G d (L.drop k) + ((d : ℝ) ^ 2 - 1) * stepQ G d (L.drop k) ∧
      |stepQ G d (L.drop k)| ≤ rrawL G d (L.drop k) := by
  obtain ⟨a, b, rest, h1, h2⟩ := drop_cons2 L k hk
  have hN' : (a :: b :: rest).Nodup := h1 ▸ hN.sublist (List.drop_sublist k L)
  have hC' : (a :: b :: rest).IsChain G.Adj := h1 ▸ hC.drop k
  have ha : a ∉ b :: rest := (List.nodup_cons.1 hN').1
  have hab : G.Adj a b := (List.isChain_cons_cons.1 hC').1
  rw [h1, h2]
  refine ⟨(hSS G b a rest ha hab).1, ?_⟩
  simp only [stepQ, rrawL]
  exact hQ G b a rest hN'.of_cons hC'.tail ha hab

open Classical in
/-- **The telescoping along a live prefix** (forest.md §4: "On live steps (F12) yields
`S_{j+1}−S_j=((d+1)/d)H_{j+1}+O(E_j)`. This proves the assertion for the full chord sum"), with
`Σ_j E_j` split into the (F10) part and the same-owner part. -/
theorem path_bound (hd : 2 ≤ d) (hSS : SStepStmt d) (hQ : QBoundStmt d) (hObs : ObsMultStmt d)
    (hSame : SameBoundStmt d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N) (hl : P.bareLiveP t (wpre w t ht)) :
    |sv P.GS d (barePath P (wpre w t ht))| ≤ |sv P.GS d [P.root]| +
        ((d : ℝ) + 1) / d * (|∑ j ∈ range (t + 1), preVal (Hf P) w j| + 1) +
        ((d : ℝ) ^ 2 - 1) * (2 * obsSum P.GS d (barePath P (wpre w t ht)) +
          2 * cumSum P.bareLiveP (Yf P) N w) ∧
      ∑ j ∈ range t, preVal (Ef P) w (j + 1) ≤
        2 * obsSum P.GS d (barePath P (wpre w t ht)) + 2 * cumSum P.bareLiveP (Yf P) N w := by
  set L := barePath P (wpre w t ht) with hLdef
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨hlv, hlen, -, -, -, -⟩ := bare_path_mass_spec P (wpre w t ht) bs hbs
  have hN : L.Nodup := hlv.2.1
  have hC : L.IsChain P.GS.Adj := hlv.2.2
  have hlenL : L.length = t + 1 := hlen
  -- prefixes
  have hpre : ∀ j (hj : j ≤ t), P.bareLiveP j (wpre w j (hj.trans ht)) ∧
      barePath P (wpre w j (hj.trans ht)) = L.drop (t - j) := by
    intro j hj
    have e := class_supermart_wpre_wpre w ht hj
    refine ⟨e ▸ live_wpre P _ hl j hj, ?_⟩
    rw [← e, barePath_wpre P _ hl j hj]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have hD0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  -- Hf and Ef on prefixes
  have hHj : ∀ j, j < t → preVal (Hf P) w (j + 1) = hv P.GS d (L.drop (t - (j + 1))) := by
    intro j hj
    obtain ⟨hlj, hpj⟩ := hpre (j + 1) hj
    unfold preVal
    rw [dif_pos ((show j + 1 ≤ t by omega).trans ht), Hf, if_pos hlj, hpj]
  have hEj : ∀ j, j < t → preVal (Ef P) w (j + 1) ≤ rrawL P.GS d (L.drop (t - (j + 1))) := by
    intro j hj
    obtain ⟨hlj, hpj⟩ := hpre (j + 1) hj
    obtain ⟨hlj0, -⟩ := hpre j (by omega)
    unfold preVal
    rw [dif_pos ((show j + 1 ≤ t by omega).trans ht)]
    simp only [Ef]
    have htail : Fin.tail (wpre w (j + 1) ((show j + 1 ≤ t by omega).trans ht)) =
        wpre w j ((show j ≤ t by omega).trans ht) := by
      funext i; simp only [Fin.tail, wpre]; congr 1; apply Fin.ext; simp only [Fin.val_succ]
      omega
    rw [htail, if_pos hlj0, if_pos hlj, hpj]
    exact min_le_right _ _
  -- the step decomposition
  have hstep : ∀ j, j < t →
      sv P.GS d (L.drop (t - (j + 1))) - sv P.GS d (L.drop (t - j)) =
        ((d : ℝ) + 1) / d * hv P.GS d (L.drop (t - (j + 1))) +
          ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1))) ∧
      |stepQ P.GS d (L.drop (t - (j + 1)))| ≤ rrawL P.GS d (L.drop (t - (j + 1))) := by
    intro j hj
    have e : t - (j + 1) + 1 = t - j := by omega
    have := step_decomp hSS hQ P.GS L hN hC (t - (j + 1)) (by omega)
    rwa [e] at this
  -- telescoping
  have htel : sv P.GS d L - sv P.GS d (L.drop t) = ∑ j ∈ range t,
      (((d : ℝ) + 1) / d * hv P.GS d (L.drop (t - (j + 1))) +
        ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1)))) := by
    have := Finset.sum_range_sub (fun j => sv P.GS d (L.drop (t - j))) t
    simp only [Nat.sub_self, List.drop_zero, Nat.sub_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j hj => (hstep j (mem_range.1 hj)).1
  have hroot : L.drop t = [P.root] := by
    have := (hpre 0 (Nat.zero_le t)).2
    rw [Nat.sub_zero] at this
    rw [← this]; rfl
  -- the error sum
  set T := ∑ j ∈ range t, rrawL P.GS d (L.drop (t - (j + 1))) with hT
  have hTle : T ≤ 2 * obsSum P.GS d L + 2 * cumSum P.bareLiveP (Yf P) N w := by
    have hsplit : ∀ j ∈ range t, rrawL P.GS d (L.drop (t - (j + 1))) ≤
        obsPartL P.GS d (L.drop (t - (j + 1))) + 2 * preVal (Yf P) w j := by
      intro j hj
      have hj' := mem_range.1 hj
      obtain ⟨a, b, rest, h1, h2⟩ := drop_cons2 L (t - (j + 1)) (by omega)
      have e : t - (j + 1) + 1 = t - j := by omega
      rw [e] at h2
      obtain ⟨hlj0, hpj0⟩ := hpre j (by omega)
      have hs := hSame P _ hlj0
      rw [hpj0, h2] at hs
      have hpv : preVal (Yf P) w j = Yf P j (wpre w j ((show j ≤ t by omega).trans ht)) := by
        unfold preVal; rw [dif_pos ((show j ≤ t by omega).trans ht)]
      rw [h1, hpv]
      exact (rrawL_le_split P.GS a (b :: rest)).trans (add_le_add le_rfl hs)
    have hobs := hObs P.GS L hN hC
    rw [hlenL] at hobs
    simp only [Nat.add_sub_cancel] at hobs
    have hobs' : ∑ j ∈ range t, obsPartL P.GS d (L.drop (t - (j + 1))) ≤ 2 * obsSum P.GS d L := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) hobs
      congr 2; omega
    have hY : ∑ j ∈ range t, preVal (Yf P) w j ≤ cumSum P.bareLiveP (Yf P) N w := by
      rw [cumSum_eq_sum]
      have hsub : range t ⊆ range N := Finset.range_subset_range.2 ht
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_)
      · have hj' := mem_range.1 hj
        unfold preVal
        rw [dif_pos ((show j ≤ t by omega).trans ht), dif_pos ((show j ≤ t by omega).trans ht)]
        dsimp only
        rw [if_pos (hpre j (by omega)).1]
      · unfold preVal
        dsimp only
        split_ifs
        · exact Yf_nonneg P _ _
        · exact le_rfl
        · exact le_rfl
    calc T ≤ ∑ j ∈ range t, (obsPartL P.GS d (L.drop (t - (j + 1))) + 2 * preVal (Yf P) w j) :=
          Finset.sum_le_sum hsplit
      _ = ∑ j ∈ range t, obsPartL P.GS d (L.drop (t - (j + 1))) +
            2 * ∑ j ∈ range t, preVal (Yf P) w j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * obsSum P.GS d L + 2 * cumSum P.bareLiveP (Yf P) N w := by linarith
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => rrawL_nonneg P.GS _
  refine ⟨?_, ?_⟩
  · -- the S bound
    have hHsum : ∑ j ∈ range t, hv P.GS d (L.drop (t - (j + 1))) =
        ∑ j ∈ range (t + 1), preVal (Hf P) w j - preVal (Hf P) w 0 := by
      rw [Finset.sum_range_succ', add_sub_cancel_right]
      exact (Finset.sum_congr rfl fun j hj => (hHj j (mem_range.1 hj)).symm)
    have hv0 : hv P.GS d [P.root] = 0 := by
      unfold hv
      refine Finset.sum_eq_zero fun e he => ?_
      exfalso
      simp only [Finset.mem_filter] at he
      obtain ⟨x, y, hxy, -, hy⟩ := he.2
      apply hy
      refine ⟨?_, Or.inl rfl⟩
      obtain ⟨-, hr, -⟩ := (mem_Aset).1 he.1
      exact hr y (by rw [hxy]; exact Sym2.mem_mk_right x y)
    have hH0 : |preVal (Hf P) w 0| ≤ 1 := by
      unfold preVal
      rw [dif_pos (Nat.zero_le N)]
      unfold Hf
      split_ifs
      · rw [show barePath P (wpre w 0 (Nat.zero_le N)) = [P.root] from rfl, hv0, abs_zero]
        exact zero_le_one
      · simp
    have hQsum : |∑ j ∈ range t, ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1)))| ≤
        ((d : ℝ) ^ 2 - 1) * T := by
      rw [← Finset.mul_sum, abs_mul, abs_of_nonneg hD0]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj => (hstep j (mem_range.1 hj)).2)) hD0
    have e2 : sv P.GS d L = sv P.GS d [P.root] +
        ((d : ℝ) + 1) / d * (∑ j ∈ range (t + 1), preVal (Hf P) w j - preVal (Hf P) w 0) +
        ∑ j ∈ range t, ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1))) := by
      have h1 : ∑ j ∈ range t, (((d : ℝ) + 1) / d * hv P.GS d (L.drop (t - (j + 1))) +
          ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1)))) =
          ((d : ℝ) + 1) / d * ∑ j ∈ range t, hv P.GS d (L.drop (t - (j + 1))) +
            ∑ j ∈ range t, ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [← hroot, ← hHsum]
      linarith [htel, h1]
    rw [e2]
    have hA : |((d : ℝ) + 1) / d * (∑ j ∈ range (t + 1), preVal (Hf P) w j - preVal (Hf P) w 0)| ≤
        ((d : ℝ) + 1) / d * (|∑ j ∈ range (t + 1), preVal (Hf P) w j| + 1) := by
      rw [abs_mul, abs_of_nonneg hq0]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hq0
    have h3 := abs_add_le (sv P.GS d [P.root] + ((d : ℝ) + 1) / d *
      (∑ j ∈ range (t + 1), preVal (Hf P) w j - preVal (Hf P) w 0))
      (∑ j ∈ range t, ((d : ℝ) ^ 2 - 1) * stepQ P.GS d (L.drop (t - (j + 1))))
    have h4 := abs_add_le (sv P.GS d [P.root]) (((d : ℝ) + 1) / d *
      (∑ j ∈ range (t + 1), preVal (Hf P) w j - preVal (Hf P) w 0))
    have h5 : ((d : ℝ) ^ 2 - 1) * T ≤ ((d : ℝ) ^ 2 - 1) *
        (2 * obsSum P.GS d L + 2 * cumSum P.bareLiveP (Yf P) N w) :=
      mul_le_mul_of_nonneg_left hTle hD0
    linarith
  · -- the E bound
    refine le_trans (Finset.sum_le_sum fun j hj => hEj j (mem_range.1 hj)) hTle

end asm2

/-! ## The reduction -/

lemma cumSum_Yf_nonneg {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (N : ℕ) (w : Word d N) : 0 ≤ cumSum P.bareLiveP (Yf P) N w := by
  classical
  rw [cumSum_eq_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold preVal
  dsimp only
  split_ifs
  · exact Yf_nonneg P _ _
  · exact le_rfl
  · exact le_rfl

/-- **The reduction of [F11-CORE]** (forest.md §4, Proof of Proposition 4, up to "This proves the
assertion for the full chord sum"): `|S_t|` is charged, from (F10), [CORE-ALT] and the sub-lemmas
[SSTEP], [QBOUND], [MBOUND], [BPART], [HBOUND], [SAME], [OBSMULT], [S0]. The charge is
`Z_alt + Z_{F10} + (1 + Σ_j 𝔼_j[weighted first-repeat forecasts])`. -/
theorem assembly {d : ℕ} (hd : 2 ≤ d) (hF10 : F10Stmt d) (H_alt_mart : AltMartStmt d)
    (hSS : SStepStmt d) (hQ : QBoundStmt d) (hM : MBoundStmt d) (hB : BPartStmt d)
    (hH : HBoundStmt d) (hSame : SameBoundStmt d) (hObs : ObsMultStmt d) (hS0 : S0Stmt d) :
    CoreStmt d := by
  obtain ⟨cf, C1f, C2f, hcf, hC2f, HF⟩ := hF10
  have hC0 : (0 : ℝ) ≤ 3 * d + 1 := by positivity
  obtain ⟨ca, C1a, C2a, hca, hC2a, HA⟩ := H_alt_mart (3 * d + 1) hC0
  obtain ⟨CS0, hCS0⟩ := hS0
  have hcy : (0 : ℝ) < 1 / (2 * 2) := by norm_num
  have hK0 : (0 : ℝ) ≤ |CS0| + 2 + 2 * C2a + (2 * C2a + (d : ℝ) ^ 2) * (2 * C2f + 2) := by
    positivity
  refine ⟨min (min ca cf / 2) (1 / (2 * 2)) / 2,
    max (max C1a C1f) (1 + 1 / (2 * 2 * Real.log 2)),
    |CS0| + 2 + 2 * C2a + (2 * C2a + (d : ℝ) ^ 2) * (2 * C2f + 2), by positivity, hK0, ?_⟩
  intro V _ _ P n hn N
  have hlen : ∀ t (w : Word d t), P.bareLiveP t w → t < n :=
    fun t w hw => lt_of_lt_of_le (live_lt_card P w hw) hn
  obtain ⟨Za, hZa, BA⟩ := HA P.bareLiveP P.bareLive_closed n hlen (Hf P) (Ef P) (Hf_abs hH P)
    (Hf_dead P) (Ef_bounds P hd) (mart_row hd hSS hM hB hH P) N
  obtain ⟨Zf, hZf, BF⟩ := HF V P n hn N
  have hZy := isCharge_of_unifRem P (Yf P) (Yf_nonneg P) (by norm_num : (0 : ℝ) < 2)
    (Yf_unifRem P hd) N n
  refine ⟨fun w => Za w + Zf w + (1 + cumSum P.bareLiveP (Yf P) N w),
    isCharge_add (by positivity) hcy (isCharge_add hca hcf hZa hZf) hZy, ?_⟩
  intro w t ht hl par hpar h hh
  simp only [fullSQ, mul_one]
  rw [fullS_eq_sv hpar]
  obtain ⟨hb1, hb2⟩ := path_bound hd hSS hQ hObs hSame P w t ht hl
  have hA := BA w t ht
  have hF := BF w t ht hl () trivial 1 le_rfl
  simp only [obsQ, mul_one] at hF
  have hS0' := hCS0 P
  have hZa1 := hZa.1 w
  have hZf1 := hZf.1 w
  have hcs := cumSum_Yf_nonneg P N w
  set cs := cumSum P.bareLiveP (Yf P) N w
  set ob := obsSum P.GS d (barePath P (wpre w t ht))
  set X := |∑ j ∈ range (t + 1), preVal (Hf P) w j|
  set SE := ∑ j ∈ range t, preVal (Ef P) w (j + 1)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hq : ((d : ℝ) + 1) / d ≤ 2 := by rw [div_le_iff₀ hd0]; linarith
  have hq0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have hob0 : 0 ≤ ob := Finset.sum_nonneg fun _ _ => by positivity
  have hX0 : 0 ≤ X := abs_nonneg _
  have hT' : 2 * ob + 2 * cs ≤ 2 * C2f * Zf w + 2 * cs := by nlinarith
  have hT'0 : 0 ≤ 2 * ob + 2 * cs := by positivity
  have hXle : X ≤ C2a * (Za w + (2 * ob + 2 * cs)) := by
    refine hA.trans (mul_le_mul_of_nonneg_left (by linarith) hC2a)
  have h1 : ((d : ℝ) + 1) / d * (X + 1) ≤ 2 * (C2a * (Za w + (2 * ob + 2 * cs)) + 1) :=
    mul_le_mul hq (by linarith) (by positivity) (by norm_num)
  have h2 : ((d : ℝ) ^ 2 - 1) * (2 * ob + 2 * cs) ≤ (d : ℝ) ^ 2 * (2 * ob + 2 * cs) :=
    mul_le_mul_of_nonneg_right (by linarith) hT'0
  have hS0'' : |sv P.GS d [P.root]| ≤ |CS0| := hS0'.trans (le_abs_self _)
  have h3 : |sv P.GS d (barePath P (wpre w t ht))| ≤
      |CS0| + 2 + 2 * C2a * Za w + (2 * C2a + (d : ℝ) ^ 2) * (2 * C2f * Zf w + 2 * cs) := by
    have h4 : (2 * C2a + (d : ℝ) ^ 2) * (2 * ob + 2 * cs) ≤
        (2 * C2a + (d : ℝ) ^ 2) * (2 * C2f * Zf w + 2 * cs) :=
      mul_le_mul_of_nonneg_left hT' (by positivity)
    nlinarith
  have hZsum : (1 : ℝ) ≤ Za w + Zf w + (1 + cs) := by linarith
  have h5 : |CS0| + 2 ≤ (|CS0| + 2) * (Za w + Zf w + (1 + cs)) := by
    nlinarith [abs_nonneg CS0]
  have h6 : 2 * C2a * Za w ≤ 2 * C2a * (Za w + Zf w + (1 + cs)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : 2 * C2f * Zf w + 2 * cs ≤ (2 * C2f + 2) * (Za w + Zf w + (1 + cs)) := by nlinarith
  have h8 : (2 * C2a + (d : ℝ) ^ 2) * (2 * C2f * Zf w + 2 * cs) ≤
      (2 * C2a + (d : ℝ) ^ 2) * ((2 * C2f + 2) * (Za w + Zf w + (1 + cs))) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

/-! ## Depth bookkeeping (generic graph; the pattern of `SCForestCharge.exists_parent`) -/

section depthfacts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma depth_le_walk {X : Finset V} {x i : V} (hi : i ∈ X) (p : G.Walk x i) :
    depth G X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma depth_spec {X : Finset V} {x : V} (hx : Rooted G X x) :
    ∃ i ∈ X, ∃ p : G.Walk x i, p.length = depth G X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : G.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma depth_of_mem {X : Finset V} {x : V} (hx : x ∈ X) : depth G X x = 0 :=
  Nat.le_zero.1 (depth_le_walk hx Walk.nil)

lemma mem_of_depth_zero {X : Finset V} {x : V} (hx : Rooted G X x) (h0 : depth G X x = 0) :
    x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hx
  rw [h0] at hp
  have hxi : x = i := Walk.eq_of_length_eq_zero hp
  subst hxi
  exact hi

lemma rooted_of_mem {X : Finset V} {x : V} (hx : x ∈ X) : Rooted G X x := ⟨x, hx, Reachable.refl _⟩

lemma rooted_of_adj {X : Finset V} {x y : V} (h : G.Adj x y) (hy : Rooted G X y) :
    Rooted G X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

/-- Depth is `1`-Lipschitz along edges. -/
lemma depth_adj {X : Finset V} {x y : V} (h : G.Adj x y) (hy : Rooted G X y) :
    depth G X x ≤ depth G X y + 1 := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hy
  have := depth_le_walk hi (Walk.cons h p)
  simp only [Walk.length_cons] at this
  omega

lemma rooted_mono {X Y : Finset V} (hXY : X ⊆ Y) {x : V} (hx : Rooted G X x) : Rooted G Y x := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hXY hi, hr⟩

lemma depth_mono {X Y : Finset V} (hXY : X ⊆ Y) {x : V} (hx : Rooted G X x) :
    depth G Y x ≤ depth G X x := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hx
  rw [← hp]; exact depth_le_walk (hXY hi) p

lemma rooted_insert {X : Finset V} {u v : V} (hv : v ∈ X) (huv : G.Adj u v) {x : V} :
    Rooted G (insert u X) x ↔ Rooted G X x := by
  constructor
  · rintro ⟨i, hi, hr⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨v, hv, hr.trans huv.reachable⟩
    · exact ⟨i, hi, hr⟩
  · exact rooted_mono (Finset.subset_insert _ _)

lemma depth_insert_le {X : Finset V} {u v : V} (hv : v ∈ X) (huv : G.Adj u v) {x : V}
    (hx : Rooted G X x) : depth G X x ≤ depth G (insert u X) x + 1 := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec ((rooted_insert hv huv).2 hx)
  rcases Finset.mem_insert.1 hi with rfl | hi
  · have := depth_le_walk hv (p.concat huv)
    rw [Walk.length_concat] at this
    omega
  · have := depth_le_walk hi p
    omega

end depthfacts

/-! ## [SSTEP] proved -/

section sstep

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma spine_cons_cons {u v : V} {l : List V} {e : Sym2 V} :
    IsSpineEdge (u :: v :: l) e ↔ e = s(u, v) ∨ IsSpineEdge (v :: l) e := by
  constructor
  · rintro ⟨a, b, rfl, h⟩
    rw [List.infix_cons_iff] at h
    rcases h with h | h
    · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl rfl
    · exact Or.inr ⟨a, b, rfl, h⟩
  · rintro (rfl | ⟨a, b, rfl, h⟩)
    · exact ⟨u, v, rfl, List.infix_cons_iff.2 (Or.inl (by simp [List.cons_prefix_cons]))⟩
    · exact ⟨a, b, rfl, List.infix_cons_iff.2 (Or.inr h)⟩

lemma oneIn_mk {D : Finset V} {x y : V} :
    OneIn D s(x, y) ↔ (x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D) := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨x, y, rfl, hx, hy⟩
    · exact ⟨y, x, Sym2.eq_swap, hy, hx⟩

/-- The step facts at `l₀ = v :: l`, `u ∉ l₀`, `u ~ v`. -/
structure StepFacts (G : SimpleGraph V) (v u : V) (l : List V) : Prop where
  rooted : ∀ x, Rooted G (u :: v :: l).toFinset x ↔ Rooted G (v :: l).toFinset x
  le : ∀ x, Rooted G (v :: l).toFinset x →
    depth G (u :: v :: l).toFinset x ≤ depth G (v :: l).toFinset x
  ge : ∀ x, Rooted G (v :: l).toFinset x →
    depth G (v :: l).toFinset x ≤ depth G (u :: v :: l).toFinset x + 1

lemma stepFacts {v u : V} {l : List V} (huv : G.Adj u v) : StepFacts G v u l := by
  have hv : v ∈ (v :: l).toFinset := by simp
  have e : (u :: v :: l).toFinset = insert u (v :: l).toFinset := List.toFinset_cons
  refine ⟨fun x => by rw [e]; exact rooted_insert hv huv, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e]; exact depth_mono (Finset.subset_insert _ _) hx
  · rw [e]; exact depth_insert_le hv huv hx

lemma mem_Dset {l₀ : List V} {u x : V} :
    x ∈ Dset G l₀ u ↔ Rooted G l₀.toFinset x ∧
      depth G (u :: l₀).toFinset x + 1 = depth G l₀.toFinset x := by
  simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]

lemma own_step {v u : V} {l : List V} (huv : G.Adj u v) (x : V) :
    Own G (u :: v :: l) x ↔ x ∈ Dset G (v :: l) u := by
  have F := stepFacts (l := l) huv
  rw [mem_Dset]
  simp only [Own, List.tail_cons, reduceCtorEq, false_or]
  rw [F.rooted]
  constructor
  · rintro ⟨hr, hlt⟩; exact ⟨hr, by have := F.ge x hr; omega⟩
  · rintro ⟨hr, heq⟩; exact ⟨hr, by omega⟩

lemma notD_eq {v u : V} {l : List V} (huv : G.Adj u v) {x : V}
    (hx : Rooted G (v :: l).toFinset x) (hD : x ∉ Dset G (v :: l) u) :
    depth G (u :: v :: l).toFinset x = depth G (v :: l).toFinset x := by
  have F := stepFacts (l := l) huv
  rw [mem_Dset] at hD
  have := F.le x hx; have := F.ge x hx
  by_contra h
  exact hD ⟨hx, by omega⟩

lemma powD (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    (-(d : ℝ)⁻¹) ^ k = -(d : ℝ) * (-(d : ℝ)⁻¹) ^ (k + 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [pow_succ]; field_simp

/-- **[SSTEP] proved.** -/
theorem sstep {d : ℕ} (hd : 2 ≤ d) : SStepStmt d := by
  intro V _ _ G v u l hu huv
  classical
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have F := stepFacts (l := l) huv
  set l₀ := v :: l with hl₀
  set D := Dset G l₀ u with hDdef
  set r := fun x => depth G l₀.toFinset x with hr
  set r' := fun x => depth G (u :: l₀).toFinset x with hr'
  have hvl : v ∈ l₀.toFinset := by simp [l₀]
  have hul : u ∉ l₀.toFinset := by simpa [l₀] using hu
  have hroot_v : Rooted G l₀.toFinset v := rooted_of_mem hvl
  have hroot_u : Rooted G l₀.toFinset u := rooted_of_adj huv hroot_v
  have hrv : depth G l₀.toFinset v = 0 := depth_of_mem hvl
  have hru : depth G l₀.toFinset u = 1 := by
    have h1 := depth_adj (X := l₀.toFinset) huv hroot_v
    have h2 : depth G l₀.toFinset u ≠ 0 := fun h => hul (mem_of_depth_zero hroot_u h)
    omega
  have hr'u : depth G (u :: l₀).toFinset u = 0 := depth_of_mem (by simp)
  have huD : u ∈ D := mem_Dset.2 ⟨hroot_u, by omega⟩
  have hvD : v ∉ D := by
    intro h; have := (mem_Dset.1 h).2; omega
  -- edges
  have hA' : Aset G (u :: l₀) = (Aset G l₀).erase s(u, v) := by
    ext e
    rw [Finset.mem_erase, mem_Aset, mem_Aset, spine_cons_cons]
    constructor
    · rintro ⟨he, hr, hs⟩
      refine ⟨fun h => hs (Or.inl h), he, fun x hx => (F.rooted x).1 (hr x hx),
        fun h => hs (Or.inr h)⟩
    · rintro ⟨hne, he, hr, hs⟩
      refine ⟨he, fun x hx => (F.rooted x).2 (hr x hx), ?_⟩
      rintro (h | h)
      · exact hne h
      · exact hs h
  have huvA : s(u, v) ∈ Aset G l₀ := by
    rw [mem_Aset]
    refine ⟨(SimpleGraph.mem_edgeSet G).2 huv, fun x hx => ?_, not_spine l₀ hul⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hroot_u
    · exact hroot_v
  have hR' : Rset G (u :: l₀) = (Rset G l₀).erase u := by
    ext x
    rw [Finset.mem_erase, mem_Rset, mem_Rset, F.rooted]
    have hh : x ∉ (u :: l₀).toFinset ↔ x ≠ u ∧ x ∉ l₀.toFinset := by
      simp only [List.toFinset_cons, Finset.mem_insert, not_or]
    rw [hh]; tauto
  have huR : u ∈ Rset G l₀ := mem_Rset.2 ⟨hroot_u, hul⟩
  have hDR : D ⊆ Rset G l₀ := by
    intro x hx
    obtain ⟨hxr, hxe⟩ := mem_Dset.1 hx
    refine mem_Rset.2 ⟨hxr, fun hxl => ?_⟩
    rw [depth_of_mem hxl] at hxe; omega
  -- pointwise weights
  have hc : (-(d : ℝ)) * (-(d : ℝ)⁻¹) = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hd0]
  have pw1 : ∀ n : ℕ, (-(d : ℝ)⁻¹) ^ n = (-(d : ℝ)) * (-(d : ℝ)⁻¹) ^ (n + 1) := by
    intro n; rw [pow_succ, mul_comm, mul_assoc, mul_comm (-(d : ℝ)⁻¹), hc, mul_one]
  have pw2 : ∀ n : ℕ, (-(d : ℝ)⁻¹) ^ n = (d : ℝ) ^ 2 * (-(d : ℝ)⁻¹) ^ (n + 2) := by
    intro n
    have h1 := pw1 n; have h2 := pw1 (n + 1)
    rw [h1, h2]; ring
  have hw : ∀ e ∈ Aset G l₀, edgeSign G (u :: l₀).toFinset d e - edgeSign G l₀.toFinset d e =
      (-(d : ℝ) - 1) * (if OneIn D e then edgeSign G l₀.toFinset d e else 0) +
        ((d : ℝ) ^ 2 - 1) * (if ∀ x ∈ e, x ∈ D then edgeSign G l₀.toFinset d e else 0) := by
    intro e he
    have hrt := (mem_Aset.1 he).2.1
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hrt x (Sym2.mem_mk_left x y)
      have hy := hrt y (Sym2.mem_mk_right x y)
      have hone : OneIn D s(x, y) ↔ (x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D) := oneIn_mk
      have hall : (∀ z ∈ s(x, y), z ∈ D) ↔ x ∈ D ∧ y ∈ D := by
        constructor
        · intro h; exact ⟨h x (Sym2.mem_mk_left x y), h y (Sym2.mem_mk_right x y)⟩
        · rintro ⟨h1, h2⟩ z hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact h1
          · exact h2
      have hes : ∀ X : Finset V, edgeSign G X d s(x, y) =
          (-(d : ℝ)⁻¹) ^ (depth G X x + depth G X y + 1) := fun X => rfl
      rw [hes, hes]
      by_cases hxD : x ∈ D <;> by_cases hyD : y ∈ D
      · rw [if_neg (by rw [hone]; tauto), if_pos (hall.2 ⟨hxD, hyD⟩),
          ← (mem_Dset.1 hxD).2, ← (mem_Dset.1 hyD).2]
        have e1 : depth G (u :: l₀).toFinset x + 1 + (depth G (u :: l₀).toFinset y + 1) + 1 =
            (depth G (u :: l₀).toFinset x + depth G (u :: l₀).toFinset y + 1) + 2 := by ring
        rw [e1]
        linear_combination pw2 (depth G (u :: l₀).toFinset x + depth G (u :: l₀).toFinset y + 1)
      · rw [if_pos (by rw [hone]; tauto), if_neg (by rw [hall]; tauto),
          ← (mem_Dset.1 hxD).2, notD_eq huv hy hyD]
        have e1 : depth G (u :: l₀).toFinset x + 1 + depth G l₀.toFinset y + 1 =
            (depth G (u :: l₀).toFinset x + depth G l₀.toFinset y + 1) + 1 := by ring
        rw [e1]
        linear_combination pw1 (depth G (u :: l₀).toFinset x + depth G l₀.toFinset y + 1)
      · rw [if_pos (by rw [hone]; tauto), if_neg (by rw [hall]; tauto),
          ← (mem_Dset.1 hyD).2, notD_eq huv hx hxD]
        have e1 : depth G l₀.toFinset x + (depth G (u :: l₀).toFinset y + 1) + 1 =
            (depth G l₀.toFinset x + depth G (u :: l₀).toFinset y + 1) + 1 := by ring
        rw [e1]
        linear_combination pw1 (depth G l₀.toFinset x + depth G (u :: l₀).toFinset y + 1)
      · rw [if_neg (by rw [hone]; tauto), if_neg (by rw [hall]; tauto),
          notD_eq huv hx hxD, notD_eq huv hy hyD]
        ring
  have hv' : ∀ x ∈ Rset G l₀, (-(d : ℝ)⁻¹) ^ (2 * depth G (u :: l₀).toFinset x) -
      (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) =
        ((d : ℝ) ^ 2 - 1) * (if x ∈ D then (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) else 0) := by
    intro x hx
    have hxr := (mem_Rset.1 hx).1
    by_cases hxD : x ∈ D
    · rw [if_pos hxD, ← (mem_Dset.1 hxD).2]
      rw [show 2 * (depth G (u :: l₀).toFinset x + 1) = 2 * depth G (u :: l₀).toFinset x + 2 by ring]
      linear_combination pw2 (2 * depth G (u :: l₀).toFinset x)
    · rw [if_neg hxD, notD_eq huv hxr hxD]; ring
  -- the second conjunct: `hv (u :: l₀) = -d · oneSum`
  have ho : ∀ x, Own G (u :: l₀) x ↔ x ∈ D := own_step huv
  have hown : ∀ e, OneOwn G (u :: l₀) e ↔ OneIn D e := by
    intro e
    simp only [OneOwn, OneIn, ho]
  have hH : hv G d (u :: l₀) = -(d : ℝ) * oneSum G d l₀ u := by
    unfold hv oneSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext e; simp only [Finset.mem_filter, hown]; exact Iff.rfl)
      fun e he => ?_
    rw [Finset.mem_filter, hA', Finset.mem_erase] at he
    have h := hw e he.1.2
    rw [if_pos he.2] at h
    have hnb : ¬ ∀ x ∈ e, x ∈ D := by
      obtain ⟨x, y, rfl, hx, hy⟩ := he.2
      intro h'; exact hy (h' y (Sym2.mem_mk_right x y))
    rw [if_neg hnb] at h
    linarith
  refine ⟨?_, hH⟩
  -- the first conjunct
  have hsumA : ∑ e ∈ Aset G (u :: l₀), edgeSign G (u :: l₀).toFinset d e -
      ∑ e ∈ Aset G l₀, edgeSign G l₀.toFinset d e =
      (-(d : ℝ) - 1) * oneSum G d l₀ u + ((d : ℝ) ^ 2 - 1) *
        ∑ e ∈ (Aset G l₀).filter (fun e => ∀ x ∈ e, x ∈ D), edgeSign G l₀.toFinset d e -
        edgeSign G l₀.toFinset d s(u, v) := by
    rw [← Finset.add_sum_erase _ _ huvA, ← hA']
    have h1 : ∑ e ∈ Aset G (u :: l₀), edgeSign G (u :: l₀).toFinset d e -
        ∑ e ∈ Aset G (u :: l₀), edgeSign G l₀.toFinset d e =
        ∑ e ∈ Aset G (u :: l₀), ((-(d : ℝ) - 1) *
          (if OneIn D e then edgeSign G l₀.toFinset d e else 0) + ((d : ℝ) ^ 2 - 1) *
          (if ∀ x ∈ e, x ∈ D then edgeSign G l₀.toFinset d e else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e he => hw e ?_
      rw [hA'] at he; exact Finset.mem_of_mem_erase he
    have h2 : ∑ e ∈ Aset G (u :: l₀), (if ∀ x ∈ e, x ∈ D then edgeSign G l₀.toFinset d e else 0) =
        ∑ e ∈ (Aset G l₀).filter (fun e => ∀ x ∈ e, x ∈ D), edgeSign G l₀.toFinset d e := by
      rw [← Finset.sum_filter, hA']
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun h => ?_, h1⟩, h2⟩
        subst h; exact hvD (h2 v (Sym2.mem_mk_right u v))
    have h3 : ∑ e ∈ Aset G (u :: l₀), (if OneIn D e then edgeSign G l₀.toFinset d e else 0) =
        oneSum G d l₀ u := by
      rw [← Finset.sum_filter]; rfl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3] at h1
    linarith
  have hsumR : ∑ x ∈ Rset G (u :: l₀), (-(d : ℝ)⁻¹) ^ (2 * depth G (u :: l₀).toFinset x) -
      ∑ x ∈ Rset G l₀, (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) =
      ((d : ℝ) ^ 2 - 1) * ∑ x ∈ D.erase u, (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) -
        (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset u) := by
    rw [← Finset.add_sum_erase _ _ huR, ← hR']
    have h1 : ∑ x ∈ Rset G (u :: l₀), (-(d : ℝ)⁻¹) ^ (2 * depth G (u :: l₀).toFinset x) -
        ∑ x ∈ Rset G (u :: l₀), (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) =
        ((d : ℝ) ^ 2 - 1) * ∑ x ∈ Rset G (u :: l₀),
          (if x ∈ D then (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => hv' x ?_
      rw [hR'] at hx; exact Finset.mem_of_mem_erase hx
    have h2 : ∑ x ∈ Rset G (u :: l₀),
        (if x ∈ D then (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) else 0) =
        ∑ x ∈ D.erase u, (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) := by
      rw [← Finset.sum_filter, hR']
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hDR h2⟩, h2⟩
    rw [h2] at h1
    linarith
  have huv_w : edgeSign G l₀.toFinset d s(u, v) = (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset u) := by
    simp only [edgeSign, Sym2.lift_mk]
    rw [hru, hrv]
  unfold sv
  rw [hH]
  have hQ : Qv G d l₀ u = ∑ e ∈ (Aset G l₀).filter (fun e => ∀ x ∈ e, x ∈ D),
      edgeSign G l₀.toFinset d e - ∑ x ∈ D.erase u, (-(d : ℝ)⁻¹) ^ (2 * depth G l₀.toFinset x) := rfl
  rw [hQ]
  have hfrac : ((d : ℝ) + 1) / d * (-(d : ℝ) * oneSum G d l₀ u) = (-(d : ℝ) - 1) * oneSum G d l₀ u := by
    field_simp; ring
  rw [hfrac]
  linarith [hsumA, hsumR, huv_w]

end sstep

/-! ## [S0] proved -/

section s0

lemma geom_le_four {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3 / 4) (m : ℕ) :
    ∑ k ∈ range m, q ^ k ≤ 4 := by
  have h := geom_sum_mul q m
  have hp := pow_nonneg hq0 m
  have hs : 0 ≤ ∑ k ∈ range m, q ^ k := Finset.sum_nonneg fun k _ => pow_nonneg hq0 k
  nlinarith

/-- **[S0] proved** (forest.md §4: "All terms of `S_0` together cost a constant by counting the
vertices at each depth"): at most `(d+1)^k` vertices at depth `k` from the root
(`GS_degree_le`), each edge weighed at either endpoint. -/
theorem s0 {d : ℕ} (hd : 2 ≤ d) : S0Stmt d := by
  refine ⟨((d : ℝ) + 1) * 4 + 4, ?_⟩
  intro V _ _ P
  classical
  set G := P.GS with hG
  set X : Finset V := [P.root].toFinset with hX
  set g : V → ℝ := fun x => ((d : ℝ)⁻¹) ^ (2 * depth G X x) with hg
  set Rt : Finset V := univ.filter (Rooted G X) with hRt
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hg0 : ∀ x, 0 ≤ g x := fun x => pow_nonneg hdi0 _
  -- vertices at depth `k`
  have hcount : ∀ k : ℕ, ((Rt.filter (fun x => depth G X x = k)).card : ℝ) ≤ ((d : ℝ) + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      have hsub : Rt.filter (fun x => depth G X x = 0) ⊆ {P.root} := by
        intro x hx
        simp only [Finset.mem_filter, hRt, Finset.mem_univ, true_and] at hx
        have := mem_of_depth_zero hx.1 hx.2
        simpa [hX] using this
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      simp only [pow_zero]
      exact_mod_cast this
    | succ k ih =>
      have hsub : Rt.filter (fun x => depth G X x = k + 1) ⊆
          (Rt.filter (fun x => depth G X x = k)).biUnion (fun y => G.neighborFinset y) := by
        intro x hx
        simp only [Finset.mem_filter, hRt, Finset.mem_univ, true_and] at hx
        have hxX : x ∉ X := fun h => by rw [depth_of_mem h] at hx; omega
        obtain ⟨y, hxy, hdy⟩ := exists_parent G X hx.1 hxX
        refine Finset.mem_biUnion.2 ⟨y, ?_, (G.mem_neighborFinset y x).2 hxy.symm⟩
        simp only [Finset.mem_filter, hRt, Finset.mem_univ, true_and]
        exact ⟨rooted_of_adj hxy.symm hx.1, by omega⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le (s := Rt.filter (fun x => depth G X x = k))
        (t := fun y => G.neighborFinset y)
      have h3 : ∑ y ∈ Rt.filter (fun x => depth G X x = k), (G.neighborFinset y).card ≤
          (Rt.filter (fun x => depth G X x = k)).card * (d + 1) := by
        refine (Finset.sum_le_card_nsmul _ _ (d + 1) fun y _ => ?_).trans (by rw [smul_eq_mul])
        rw [G.card_neighborFinset_eq_degree]; exact P.GS_degree_le y
      have h4 : ((Rt.filter (fun x => depth G X x = k + 1)).card : ℝ) ≤
          ((Rt.filter (fun x => depth G X x = k)).card : ℝ) * ((d : ℝ) + 1) := by
        exact_mod_cast h1.trans (h2.trans h3)
      rw [pow_succ]
      exact h4.trans (mul_le_mul_of_nonneg_right ih (by positivity))
  -- the vertex sum
  have hgsum : ∑ x ∈ Rt, g x ≤ 4 := by
    have hfib := Finset.sum_fiberwise_of_maps_to' (s := Rt) (t := Rt.image (depth G X))
      (g := depth G X) (fun x hx => Finset.mem_image_of_mem _ hx)
      (fun k => ((d : ℝ)⁻¹) ^ (2 * k))
    have e1 : ∑ x ∈ Rt, g x = ∑ k ∈ Rt.image (depth G X),
        ∑ x ∈ Rt.filter (fun x => depth G X x = k), ((d : ℝ)⁻¹) ^ (2 * k) := hfib.symm
    rw [e1]
    set q : ℝ := ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 3 / 4 := by
      rw [hq, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    have hM := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => q ^ k) (s := Rt.image (depth G X))
      (t := range ((Rt.image (depth G X)).sup id + 1)) (fun k hk => Finset.mem_range.2
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))) (fun k _ _ => pow_nonneg hq0 k)
    refine le_trans ?_ (hM.trans (geom_le_four hq0 hq1 _))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Rt.filter (fun x => depth G X x = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k)
        ≤ ((d : ℝ) + 1) ^ k * ((d : ℝ)⁻¹) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (hcount k) (pow_nonneg hdi0 _)
      _ = q ^ k := by rw [hq, mul_pow, pow_mul]
  -- an edge is weighed at either endpoint
  have hedge : ∀ e ∈ Aset G [P.root], ∀ z ∈ e, |edgeSign G X d e| ≤ g z := by
    intro e he
    have hrt := (mem_Aset.1 he).2.1
    have hadj := (mem_Aset.1 he).1
    induction e using Sym2.ind with
    | _ x y =>
      intro z hz
      have hx := hrt x (Sym2.mem_mk_left x y)
      have hy := hrt y (Sym2.mem_mk_right x y)
      have hxy : G.Adj x y := hadj
      simp only [edgeSign, Sym2.lift_mk, abs_pow, abs_neg, abs_inv, Nat.abs_cast, hg]
      refine pow_le_pow_of_le_one hdi0 hdi1 ?_
      have h1 : depth G X x ≤ depth G X y + 1 := depth_adj hxy hy
      have h2 : depth G X y ≤ depth G X x + 1 := depth_adj hxy.symm hx
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega
  have hA : ∑ e ∈ Aset G [P.root], |edgeSign G X d e| ≤ ((d : ℝ) + 1) * ∑ x ∈ Rt, g x := by
    have hmap : ∀ e ∈ Aset G [P.root], e.out.1 ∈ Rt := by
      intro e he
      simp only [hRt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_Aset.1 he).2.1 _ (Sym2.out_fst_mem e)
    have hfib := Finset.sum_fiberwise_of_maps_to' (s := Aset G [P.root]) (t := Rt)
      (g := fun e => e.out.1) hmap g
    calc ∑ e ∈ Aset G [P.root], |edgeSign G X d e|
        ≤ ∑ e ∈ Aset G [P.root], g e.out.1 :=
          Finset.sum_le_sum fun e he => hedge e he _ (Sym2.out_fst_mem e)
      _ = ∑ x ∈ Rt, ∑ e ∈ (Aset G [P.root]).filter (fun e => e.out.1 = x), g x := hfib.symm
      _ ≤ ∑ x ∈ Rt, ((d : ℝ) + 1) * g x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
          have hsub : (Aset G [P.root]).filter (fun e => e.out.1 = x) ⊆ G.incidenceFinset x := by
            intro e he
            simp only [Finset.mem_filter] at he
            rw [SimpleGraph.mem_incidenceFinset]
            refine ⟨(mem_Aset.1 he.1).1, ?_⟩
            rw [← he.2]; exact Sym2.out_fst_mem e
          have := (Finset.card_le_card hsub).trans
            ((G.card_incidenceFinset_eq_degree x).le.trans (P.GS_degree_le x))
          exact_mod_cast this
      _ = ((d : ℝ) + 1) * ∑ x ∈ Rt, g x := by rw [Finset.mul_sum]
  have hR : |∑ x ∈ Rset G [P.root], (-(d : ℝ)⁻¹) ^ (2 * depth G X x)| ≤ ∑ x ∈ Rt, g x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hg0 x)
    · simp only [abs_pow, abs_neg, abs_inv, Nat.abs_cast, hg]
    · intro x hx
      simp only [hRt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_Rset.1 hx).1
  unfold sv
  have h1 := abs_sub (∑ e ∈ Aset G [P.root], edgeSign G X d e)
    (∑ x ∈ Rset G [P.root], (-(d : ℝ)⁻¹) ^ (2 * depth G X x))
  have h2 := Finset.abs_sum_le_sum_abs (fun e => edgeSign G X d e) (Aset G [P.root])
  have h3 : ((d : ℝ) + 1) * ∑ x ∈ Rt, g x ≤ ((d : ℝ) + 1) * 4 :=
    mul_le_mul_of_nonneg_left hgsum (by positivity)
  linarith

end s0

/-! ## Own-consistent forests and arms -/

section ownforest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma rooted_tail {v w : V} {l : List V} (hvw : G.Adj v w) {x : V} :
    Rooted G (v :: w :: l).toFinset x ↔ Rooted G (w :: l).toFinset x := by
  rw [List.toFinset_cons]; exact rooted_insert (by simp) hvw

lemma own_cons_cons {v w : V} {l : List V} {x : V} :
    Own G (v :: w :: l) x ↔ Rooted G (v :: w :: l).toFinset x ∧
      depth G (v :: w :: l).toFinset x < depth G (w :: l).toFinset x := by
  simp [Own]

lemma own_single {v x : V} : Own G [v] x ↔ Rooted G [v].toFinset x := by simp [Own]

/-- A parent of the same owner class exists (forest.md §4: "The owner of a vertex is the first
pivot reached on the parent path"). -/
lemma exists_own_parent {v : V} {l : List V} (hC : (v :: l).IsChain G.Adj) {x : V}
    (hx : Rooted G (v :: l).toFinset x) (hxv : x ∉ (v :: l).toFinset) :
    ∃ y, G.Adj x y ∧ depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x ∧
      (Own G (v :: l) x ↔ Own G (v :: l) y) := by
  cases l with
  | nil =>
    obtain ⟨y, hxy, hdy⟩ := exists_parent G _ hx hxv
    refine ⟨y, hxy, hdy, ?_⟩
    rw [own_single, own_single]
    exact ⟨fun _ => rooted_of_adj hxy.symm hx, fun _ => hx⟩
  | cons w l =>
    have hvw : G.Adj v w := (List.isChain_cons_cons.1 hC).1
    have hls : (w :: l).toFinset ⊆ (v :: w :: l).toFinset := by
      rw [List.toFinset_cons (a := v)]; exact Finset.subset_insert _ _
    have hxl : Rooted G (w :: l).toFinset x := (rooted_tail hvw).1 hx
    by_cases ho : Own G (v :: w :: l) x
    · obtain ⟨-, hlt⟩ := own_cons_cons.1 ho
      obtain ⟨i, hi, p, hp⟩ := depth_spec hx
      cases p with
      | nil => exact absurd hi hxv
      | @cons _ y _ hxy q =>
        have hyr : Rooted G (v :: w :: l).toFinset y := rooted_of_adj hxy.symm hx
        have h1 := depth_le_walk hi q
        have h2 := depth_adj hxy hyr
        simp only [Walk.length_cons] at hp
        have hdy : depth G (v :: w :: l).toFinset y + 1 = depth G (v :: w :: l).toFinset x := by
          omega
        refine ⟨y, hxy, hdy, fun _ => ?_, fun _ => ho⟩
        rw [own_cons_cons]
        refine ⟨hyr, ?_⟩
        have hyl : Rooted G (w :: l).toFinset y := (rooted_tail hvw).1 hyr
        have h3 := depth_adj hxy hyl
        omega
    · have hle : depth G (w :: l).toFinset x ≤ depth G (v :: w :: l).toFinset x := by
        by_contra h
        exact ho (own_cons_cons.2 ⟨hx, by omega⟩)
      have hge := depth_mono hls hxl
      obtain ⟨i, hi, p, hp⟩ := depth_spec hxl
      cases p with
      | nil => exact absurd (hls hi) hxv
      | @cons _ y _ hxy q =>
        have hyl : Rooted G (w :: l).toFinset y := ⟨i, hi, q.reachable⟩
        have hyr : Rooted G (v :: w :: l).toFinset y := rooted_mono hls hyl
        have h1 := depth_le_walk hi q
        have h2 := depth_adj hxy hyr
        have h3 := depth_mono hls hyl
        simp only [Walk.length_cons] at hp
        refine ⟨y, hxy, by omega, fun h => absurd h ho, fun h => ?_⟩
        exfalso
        have := (own_cons_cons.1 h).2
        omega

/-- **[OWNF] An own-consistent breadth-first forest exists** for every path. -/
lemma exists_ownForest {v : V} {l : List V} (hC : (v :: l).IsChain G.Adj) :
    ∃ par, IsOwnForest G (v :: l) par := by
  classical
  refine ⟨fun x => if h : Rooted G (v :: l).toFinset x ∧ x ∉ (v :: l).toFinset then
    some (exists_own_parent hC h.1 h.2).choose else none, fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y hxy => ?_⟩
  · exact ⟨_, dif_pos h, (exists_own_parent hC h.1 h.2).choose_spec.1,
      (exists_own_parent hC h.1 h.2).choose_spec.2.1⟩
  · refine dif_neg ?_
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h2 h
    · exact h h1
  · by_cases h : Rooted G (v :: l).toFinset x ∧ x ∉ (v :: l).toFinset
    · simp only [dif_pos h, Option.some.injEq] at hxy
      rw [← hxy]
      exact (exists_own_parent hC h.1 h.2).choose_spec.2.2
    · simp only [dif_neg h] at hxy
      exact absurd hxy (by simp)

lemma oforest_spec {v : V} {l : List V} (hC : (v :: l).IsChain G.Adj) :
    IsOwnForest G (v :: l) (oforest G (v :: l)) := by
  classical
  have h := exists_ownForest hC
  unfold oforest
  rw [dif_pos h]
  exact h.choose_spec

/-- Arms: rooted, one level per step. -/
lemma arm_spec {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) : ∀ k, k ≤ depth G X x →
      armAt G X par x k = (fun y => (par y).getD y)^[k] x ∧
      Rooted G X (armAt G X par x k) ∧ depth G X (armAt G X par x k) + k = depth G X x
  | 0, _ => by simp [armAt, hx]
  | k + 1, hk => by
    obtain ⟨e, hr, hd⟩ := arm_spec hpar hx k (by omega)
    have hnot : armAt G X par x k ∉ X := fun h => by rw [depth_of_mem h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have e' : armAt G X par x (k + 1) = (fun y => (par y).getD y)^[k + 1] x := by
      simp [armAt, Nat.min_eq_left hk]
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', ← e, hy]; rfl
    refine ⟨e', ?_, ?_⟩
    · rw [e', hstep]; exact rooted_of_adj hadj.symm hr
    · rw [e', hstep]; omega

lemma arm_step {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) {k : ℕ} (hk : k < depth G X x) :
    par (armAt G X par x k) = some (armAt G X par x (k + 1)) ∧
      G.Adj (armAt G X par x k) (armAt G X par x (k + 1)) := by
  obtain ⟨e, hr, hd⟩ := arm_spec hpar hx k hk.le
  obtain ⟨e1, -, -⟩ := arm_spec hpar hx (k + 1) hk
  have hnot : armAt G X par x k ∉ X := fun h => by rw [depth_of_mem h] at hd; omega
  obtain ⟨y, hy, hadj, -⟩ := (hpar _).1 ⟨hr, hnot⟩
  have : armAt G X par x (k + 1) = y := by
    rw [e1, Function.iterate_succ_apply', ← e, hy]; rfl
  rw [this]; exact ⟨hy, hadj⟩

lemma arm_end {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) : armAt G X par x (depth G X x) ∈ X := by
  obtain ⟨-, hr, hd⟩ := arm_spec hpar hx _ le_rfl
  exact mem_of_depth_zero hr (by omega)

lemma arm_own {l : List V} {par : V → Option V} (hF : IsOwnForest G l par) {x : V}
    (hx : Rooted G l.toFinset x) : ∀ k, k ≤ depth G l.toFinset x →
      (Own G l (armAt G l.toFinset par x k) ↔ Own G l x)
  | 0, _ => by simp [armAt]
  | k + 1, hk => by
    have ih := arm_own hF hx k (by omega)
    obtain ⟨hy, -⟩ := arm_step hF.1 hx (k := k) (by omega)
    rw [← ih]
    exact (hF.2 _ _ hy).symm

lemma own_mem_head {v : V} {l : List V} (hN : (v :: l).Nodup) {z : V} (hz : Own G (v :: l) z)
    (hzl : z ∈ (v :: l).toFinset) : z = v := by
  cases l with
  | nil => simpa using hzl
  | cons w l =>
    have h := (own_cons_cons.1 hz).2
    rw [depth_of_mem hzl] at h
    have : z ∉ (w :: l).toFinset := fun h' => by rw [depth_of_mem h'] at h; omega
    simp only [List.toFinset_cons, Finset.mem_insert] at hzl this
    tauto

end ownforest

/-! ## [BPART] proved -/

section bpart

variable {d : ℕ}

lemma isFirst_unique {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : List V}
    {par : V → Option V} {u u' : V} {e : Sym2 V} (h : IsFirst G l par u e)
    (h' : IsFirst G l par u' e) : u = u' := by
  obtain ⟨x, y, rfl, hx, hy, hb⟩ := h
  obtain ⟨x', y', he, hx', hy', hb'⟩ := h'
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hb with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hb' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  · exact absurd hx hy'

lemma isFirst_oneOwn {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : List V}
    {par : V → Option V} {u : V} {e : Sym2 V} (h : IsFirst G l par u e) : OneOwn G l e := by
  obtain ⟨x, y, rfl, hx, hy, -⟩ := h
  exact ⟨x, y, rfl, hx, hy⟩

lemma isFirst_exists {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : List V}
    (par : V → Option V) {e : Sym2 V} (h : OneOwn G l e) : ∃ u, IsFirst G l par u e := by
  classical
  obtain ⟨x, y, rfl, hx, hy⟩ := h
  by_cases hxl : x ∈ l.toFinset
  · exact ⟨y, x, y, rfl, hx, hy, Or.inl ⟨hxl, rfl⟩⟩
  · exact ⟨_, x, y, rfl, hx, hy, Or.inr ⟨hxl, rfl⟩⟩

/-- The first step of a route of `H_j` is a slot of the current vertex. -/
lemma first_slot {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (bs : BareState V) (hbs : P.bareRun w = some bs) {u : V} {e : Sym2 V}
    (he : e ∈ Aset P.GS (barePath P w)) (hf : IsFirst P.GS (barePath P w)
      (oforest P.GS (barePath P w)) u e) : ∃ s, P.slots bs.cur bs.pred s = some u := by
  obtain ⟨hlv, -, hhead, hvis, hroot, hpredadj⟩ := bare_path_mass_spec P w bs hbs
  have hpred := cnp_pred P w bs hbs
  obtain ⟨l', hl'⟩ : ∃ l', barePath P w = bs.cur :: l' := by
    cases h : barePath P w with
    | nil => rw [h] at hhead; simp at hhead
    | cons a l' => rw [h] at hhead; simp at hhead; exact ⟨l', by rw [hhead]⟩
  have hN : (bs.cur :: l').Nodup := hl' ▸ hlv.2.1
  have hC : (bs.cur :: l').IsChain P.GS.Adj := hl' ▸ hlv.2.2
  have hF := oforest_spec hC
  rw [hl'] at he hf hvis hpred
  obtain ⟨x, y, rfl, hx, hy, hb⟩ := hf
  -- `u` is a `G[S]`-neighbour of the current vertex, not its predecessor
  have key : P.GS.Adj bs.cur u ∧ bs.pred ≠ some u := by
    rcases hb with ⟨hxl, hyu⟩ | ⟨hxl, hau⟩
    · have hxc := own_mem_head hN hx hxl
      have hadj : P.GS.Adj x y := (mem_Aset.1 he).1
      rw [hxc, hyu] at hadj
      refine ⟨hadj, fun hp => ?_⟩
      rw [hpred] at hp
      obtain ⟨-, -, hns⟩ := mem_Aset.1 he
      apply hns
      cases l' with
      | nil => simp at hp
      | cons b rest =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        rw [hxc, hyu, ← hp]
        exact ⟨bs.cur, b, rfl, List.infix_cons_iff.2 (Or.inl (by simp [List.cons_prefix_cons]))⟩
    · have hxr : Rooted P.GS (bs.cur :: l').toFinset x := (mem_Aset.1 he).2.1 x (Sym2.mem_mk_left x y)
      have hd1 : 1 ≤ depth P.GS (bs.cur :: l').toFinset x := by
        by_contra h
        exact hxl (mem_of_depth_zero hxr (by omega))
      have e1 : depth P.GS (bs.cur :: l').toFinset x - 1 + 1 =
          depth P.GS (bs.cur :: l').toFinset x := by omega
      obtain ⟨-, hadj⟩ := arm_step hF.1 hxr (k := depth P.GS (bs.cur :: l').toFinset x - 1) (by omega)
      rw [e1] at hadj
      have hend := arm_end hF.1 hxr
      have hown := (arm_own hF hxr _ le_rfl).2 hx
      have hc := own_mem_head hN hown hend
      rw [hc, hau] at hadj
      obtain ⟨-, hr1, hd⟩ := arm_spec hF.1 hxr (depth P.GS (bs.cur :: l').toFinset x - 1) (by omega)
      rw [hau] at hr1 hd
      refine ⟨hadj.symm, fun hp => ?_⟩
      obtain ⟨-, hpv⟩ := hpredadj _ hp
      have hpl := (hvis _).1 hpv
      have := depth_of_mem (G := P.GS) (List.mem_toFinset.2 hpl)
      omega
  obtain ⟨hadj, hne⟩ := key
  exact P.slot_cover bs.cur bs.pred u hadj.2.2 hadj.1 hne hroot
    (fun z hz => (hpredadj z hz).1)

/-- **[BPART] proved.** -/
theorem bpart : BPartStmt d := by
  intro V _ _ P t w bs hbs
  classical
  set L := barePath P w with hL
  have hslot : ∀ s : Fin d, (P.slots bs.cur bs.pred s).elim 0 (fun u => Bv P.GS d L u) =
      ∑ e ∈ Aset P.GS L, (if ∃ u, P.slots bs.cur bs.pred s = some u ∧
        IsFirst P.GS L (oforest P.GS L) u e then edgeSign P.GS L.toFinset d e else 0) := by
    intro s
    cases hs : P.slots bs.cur bs.pred s with
    | none => simp
    | some u =>
      simp only [Option.elim, Bv, Finset.sum_filter, Option.some.injEq, exists_eq_left']
  rw [Finset.sum_congr rfl fun s _ => hslot s, Finset.sum_comm, hv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases ho : OneOwn P.GS L e
  · rw [if_pos ho]
    obtain ⟨u, hu⟩ := isFirst_exists (oforest P.GS L) ho
    obtain ⟨s₀, hs₀⟩ := first_slot P w bs hbs he hu
    rw [Finset.sum_eq_single s₀]
    · rw [if_pos ⟨u, hs₀, hu⟩]
    · intro s _ hs
      rw [if_neg]
      rintro ⟨u', hs', hu'⟩
      rw [← isFirst_unique hu hu'] at hs'
      exact hs (P.slot_inj _ _ _ _ _ hs' hs₀)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg ho]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]
    rintro ⟨u', -, hu'⟩
    exact ho (isFirst_oneOwn hu')

end bpart

/-! ## Arm lists -/

section armlist

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `[x, par x, …]` (`n` vertices, newest first along the descent). -/
def armList (par : V → Option V) : V → ℕ → List V
  | _, 0 => []
  | x, n + 1 => x :: armList par ((par x).getD x) n

lemma armList_length (par : V → Option V) : ∀ x n, (armList par x n).length = n
  | _, 0 => rfl
  | x, n + 1 => by simp [armList, armList_length par _ n]

lemma mem_armList (par : V → Option V) : ∀ x n z, z ∈ armList par x n ↔
    ∃ i < n, (fun y => (par y).getD y)^[i] x = z
  | x, 0, z => by simp [armList]
  | x, n + 1, z => by
    simp only [armList, List.mem_cons, mem_armList par _ n z]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, by omega, by rw [Function.iterate_succ_apply]⟩

lemma armList_head (par : V → Option V) (x : V) {n : ℕ} (hn : 0 < n) :
    (armList par x n).head? = some x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

lemma armList_getLast (par : V → Option V) : ∀ x n, 0 < n →
    (armList par x n).getLast? = some ((fun y => (par y).getD y)^[n - 1] x)
  | x, 1, _ => rfl
  | x, n + 2, _ => by
    have ih := armList_getLast par ((par x).getD x) (n + 1) (by omega)
    have e : armList par x (n + 2) = x :: armList par ((par x).getD x) (n + 1) := rfl
    rw [e, List.getLast?_cons, ih]
    simp only [Option.getD_some, Nat.add_sub_cancel]
    rw [show n + 2 - 1 = n + 1 by omega, Function.iterate_succ_apply]

lemma armList_chain (par : V → Option V) : ∀ x n,
    (∀ i, i + 1 < n → G.Adj ((fun y => (par y).getD y)^[i] x)
      ((fun y => (par y).getD y)^[i + 1] x)) → (armList par x n).IsChain G.Adj
  | _, 0, _ => List.IsChain.nil
  | x, n + 1, h => by
    have e : armList par x (n + 1) = x :: armList par ((par x).getD x) n := rfl
    rw [e, List.isChain_cons]
    refine ⟨fun y hy => ?_, armList_chain par _ n fun i hi => ?_⟩
    · cases n with
      | zero => simp [armList] at hy
      | succ n =>
        rw [armList_head par _ (by omega)] at hy
        cases hy
        exact h 0 (by omega)
    · have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this

lemma armList_nodup (par : V → Option V) : ∀ x n,
    (∀ i j, i < n → j < n → (fun y => (par y).getD y)^[i] x = (fun y => (par y).getD y)^[j] x →
      i = j) → (armList par x n).Nodup
  | _, 0, _ => List.nodup_nil
  | x, n + 1, h => by
    have e : armList par x (n + 1) = x :: armList par ((par x).getD x) n := rfl
    rw [e, List.nodup_cons]
    refine ⟨fun hx => ?_, armList_nodup par _ n fun i j hi hj hij => ?_⟩
    · obtain ⟨i, hi, hix⟩ := (mem_armList par _ n x).1 hx
      rw [← Function.iterate_succ_apply] at hix
      have := h (i + 1) 0 (by omega) (by omega) hix
      omega
    · have := h (i + 1) (j + 1) (by omega) (by omega)
        (by rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact hij)
      omega

/-- In a breadth-first forest, the arm of a rooted vertex: its vertices are `f^[i] x`, `i < r(x)`,
off `X`, at depth `r(x) − i`; consecutive ones are adjacent; it is a nodup chain. -/
lemma arm_iter {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) {i : ℕ} (hi : i ≤ depth G X x) :
    Rooted G X ((fun y => (par y).getD y)^[i] x) ∧
      depth G X ((fun y => (par y).getD y)^[i] x) + i = depth G X x := by
  obtain ⟨e, hr, hd⟩ := arm_spec hpar hx i hi
  rw [← e]; exact ⟨hr, hd⟩

lemma arm_iter_adj {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) {i : ℕ} (hi : i < depth G X x) :
    G.Adj ((fun y => (par y).getD y)^[i] x) ((fun y => (par y).getD y)^[i + 1] x) := by
  obtain ⟨e, -, -⟩ := arm_spec hpar hx i hi.le
  obtain ⟨e1, -, -⟩ := arm_spec hpar hx (i + 1) hi
  rw [← e, ← e1]; exact (arm_step hpar hx hi).2

lemma armList_spec {X : Finset V} {par : V → Option V} (hpar : IsBFSForest G X par) {x : V}
    (hx : Rooted G X x) :
    (armList par x (depth G X x)).IsChain G.Adj ∧ (armList par x (depth G X x)).Nodup ∧
      ∀ z ∈ armList par x (depth G X x), z ∉ X := by
  refine ⟨armList_chain par x _ fun i hi => arm_iter_adj hpar hx (by omega),
    armList_nodup par x _ fun i j hi hj hij => ?_, fun z hz => ?_⟩
  · have h1 := (arm_iter hpar hx hi.le).2
    have h2 := (arm_iter hpar hx hj.le).2
    rw [hij] at h1; omega
  · obtain ⟨i, hi, rfl⟩ := (mem_armList par x _ z).1 hz
    intro hz
    have h1 := (arm_iter hpar hx hi.le).2
    rw [depth_of_mem hz] at h1; omega

end armlist

/-! ## Routes of `H_j` as failing extensions -/

section hroute

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The route of the `H_j` edge `s(x, y)` (`x` owned by `v_j`, `y` not; forest.md §4: "Trace such a
chord from `v_j`, along its arm, over the chord, then along the other arm to its owner"), newest
first, with its failing vertex (the spine end of the arm of `y`). -/
def hRoute (par : V → Option V) (l : List V) (x y : V) (rx ry : ℕ) : List V × V :=
  ((armList par y ry).reverse ++ armList par x rx ++ l, (fun z => (par z).getD z)^[ry] y)

lemma own_head {v : V} {l : List V} (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) :
    Own G (v :: l) v := by
  cases l with
  | nil => exact own_single.2 (rooted_of_mem (by simp))
  | cons w l =>
    have hvw : G.Adj v w := (List.isChain_cons_cons.1 hC).1
    refine own_cons_cons.2 ⟨rooted_of_mem (by simp), ?_⟩
    rw [depth_of_mem (by simp)]
    have hr : Rooted G (w :: l).toFinset v := rooted_of_adj hvw (rooted_of_mem (by simp))
    have hv : v ∉ (w :: l).toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.1 hN).1
    by_contra h
    exact hv (mem_of_depth_zero hr (by omega))

lemma tail_head_append (P : List V) (v : V) (l : List V) :
    (2 ≤ P.length → ∃ a ∈ P, (P ++ v :: l).tail.head? = some a) ∧
      (P.length = 1 → (P ++ v :: l).tail.head? = some v) ∧
      (P.length = 0 → (P ++ v :: l).tail.head? = l.head?) := by
  rcases P with _ | ⟨a, _ | ⟨b, P⟩⟩
  · simp
  · simp
  · refine ⟨fun _ => ⟨b, by simp, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩

/-- **The route is a failing extension** (forest.md §4: "All the routes contributing to `H_j` give
disjoint future first-repeat events under the bare law, since a route uses just one chord, and no
route can reverse the incoming dart"). -/
lemma hRoute_spec {v : V} {l : List V} (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj)
    {x y : V} (he : s(x, y) ∈ Aset G (v :: l)) (hx : Own G (v :: l) x)
    (hy : ¬ Own G (v :: l) y) :
    let σz := hRoute (oforest G (v :: l)) (v :: l) x y (depth G (v :: l).toFinset x)
      (depth G (v :: l).toFinset y)
    σz.1.Nodup ∧ σz.1.IsChain G.Adj ∧ σz.1.getLast? = (v :: l).getLast? ∧ (v :: l) <:+ σz.1 ∧
      σz.2 ∈ σz.1 ∧ (∀ a, σz.1.head? = some a → G.Adj a σz.2) ∧ σz.1.tail.head? ≠ some σz.2 ∧
      σz.1.length = depth G (v :: l).toFinset x + depth G (v :: l).toFinset y + (v :: l).length := by
  intro σz
  simp only [σz, hRoute, List.append_assoc]
  have hF := oforest_spec (G := G) hC
  set F := oforest G (v :: l) with hFdef
  set L := v :: l with hL
  set rx := depth G L.toFinset x
  set ry := depth G L.toFinset y
  set f := fun z => (F z).getD z
  obtain ⟨hadj, hrt, hns⟩ := mem_Aset.1 he
  have hxy : G.Adj x y := hadj
  have hxr : Rooted G L.toFinset x := hrt x (Sym2.mem_mk_left x y)
  have hyr : Rooted G L.toFinset y := hrt y (Sym2.mem_mk_right x y)
  obtain ⟨hXc, hXn, hXo⟩ := armList_spec hF.1 hxr
  obtain ⟨hYc, hYn, hYo⟩ := armList_spec hF.1 hyr
  -- classes along the arms
  have hXown : ∀ z ∈ armList F x rx, Own G L z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (mem_armList F x rx z).1 hz
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hxr i hi.le
    rw [← e]; exact (arm_own hF hxr i hi.le).2 hx
  have hYown : ∀ z ∈ armList F y ry, ¬ Own G L z := by
    intro z hz ho
    obtain ⟨i, hi, rfl⟩ := (mem_armList F y ry z).1 hz
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hyr i hi.le
    rw [← e] at ho; exact hy ((arm_own hF hyr i hi.le).1 ho)
  -- the spine ends
  have hxend : f^[rx] x = v := by
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hxr rx le_rfl
    have hm := arm_end hF.1 hxr
    have ho := (arm_own hF hxr rx le_rfl).2 hx
    rw [← e]; exact own_mem_head hN ho hm
  have hzL : f^[ry] y ∈ L.toFinset := by
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hyr ry le_rfl
    rw [← e]; exact arm_end hF.1 hyr
  have hzown : ¬ Own G L (f^[ry] y) := by
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hyr ry le_rfl
    rw [← e]; intro h; exact hy ((arm_own hF hyr ry le_rfl).1 h)
  have hvown : Own G L v := own_head hN hC
  have hzv : f^[ry] y ≠ v := fun h => hzown (h ▸ hvown)
  have hXL : ∀ z ∈ armList F x rx, z ∉ L := fun z hz h => hXo z hz (List.mem_toFinset.2 h)
  have hYL : ∀ z ∈ armList F y ry, z ∉ L := fun z hz h => hYo z hz (List.mem_toFinset.2 h)
  -- the junction vertices
  have hxhead : (armList F x rx ++ L).head? = some x := by
    rcases Nat.eq_zero_or_pos rx with h0 | hpos
    · have : armList F x rx = [] := by rw [h0]; rfl
      rw [this, List.nil_append]
      have hxl : x ∈ L.toFinset := mem_of_depth_zero hxr h0
      rw [own_mem_head hN hx hxl]; rfl
    · rw [List.head?_append, armList_head F x hpos]; rfl
  have hchainXL : (armList F x rx ++ L).IsChain G.Adj := by
    refine List.isChain_append.2 ⟨hXc, hC, fun a ha b hb => ?_⟩
    rcases Nat.eq_zero_or_pos rx with h0 | hpos
    · rw [h0] at ha; simp [armList] at ha
    · rw [armList_getLast F x rx hpos] at ha
      cases ha
      simp only [hL, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have := arm_iter_adj hF.1 hxr (i := rx - 1) (by omega)
      rwa [show rx - 1 + 1 = rx by omega, hxend] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nodup
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 hYn,
      List.nodup_append.2 ⟨hXn, hN, fun a ha b hb hab => hXL a ha (hab ▸ hb)⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_reverse] at ha
    subst hab
    rcases List.mem_append.1 hb with hb | hb
    · exact hYown a ha (hXown a hb)
    · exact hYL a ha hb
  · -- chain
    refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hYc.imp fun a b h => h.symm),
      hchainXL, fun a ha b hb => ?_⟩
    rw [List.getLast?_reverse] at ha
    rw [hxhead] at hb
    cases hb
    rcases Nat.eq_zero_or_pos ry with h0 | hpos
    · rw [h0] at ha; simp [armList] at ha
    · rw [armList_head F y hpos] at ha
      cases ha
      exact hxy.symm
  · -- last element
    rw [List.getLast?_append, List.getLast?_append]
    have : L.getLast? ≠ none := by simp [hL]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 this
    rw [ha]; rfl
  · exact ⟨(armList F y ry).reverse ++ armList F x rx, by simp [List.append_assoc]⟩
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_toFinset.1 hzL))
  · -- the head is adjacent to the failing vertex
    intro a ha
    rcases Nat.eq_zero_or_pos ry with h0 | hpos
    · have : armList F y ry = [] := by rw [h0]; rfl
      rw [this, List.reverse_nil, List.nil_append, hxhead] at ha
      cases ha
      rw [h0]; exact hxy
    · rw [List.head?_append, List.head?_reverse, armList_getLast F y ry hpos] at ha
      cases ha
      have := arm_iter_adj hF.1 hyr (i := ry - 1) (by omega)
      rwa [show ry - 1 + 1 = ry by omega] at this
  · -- the predecessor of the head is not the failing vertex
    have hPL : ∀ z ∈ (armList F y ry).reverse ++ armList F x rx, z ∉ L := by
      intro z hz
      rcases List.mem_append.1 hz with h | h
      · exact hYL z (List.mem_reverse.1 h)
      · exact hXL z h
    have hlenP : ((armList F y ry).reverse ++ armList F x rx).length = ry + rx := by
      simp [armList_length]
    have hassoc : (armList F y ry).reverse ++ (armList F x rx ++ L) =
        ((armList F y ry).reverse ++ armList F x rx) ++ v :: l := by simp [hL]
    rw [hassoc]
    obtain ⟨h2, h1, h0⟩ := tail_head_append ((armList F y ry).reverse ++ armList F x rx) v l
    rcases Nat.lt_or_ge (ry + rx) 2 with hlt | hge
    · rcases Nat.lt_or_ge (ry + rx) 1 with hlt' | hge'
      · rw [h0 (by omega)]
        intro hl
        have hry : ry = 0 := by omega
        have hrx : rx = 0 := by omega
        have hxv : x = v := by
          rw [← hxend, hrx]; rfl
        have hyz : f^[ry] y = y := by rw [hry]; rfl
        rw [hyz] at hl
        apply hns
        cases l with
        | nil => simp at hl
        | cons w l' =>
          simp only [List.head?_cons, Option.some.injEq] at hl
          rw [hxv, ← hl]
          exact ⟨v, w, rfl, List.infix_cons_iff.2 (Or.inl (by simp [List.cons_prefix_cons]))⟩
      · rw [h1 (by omega)]
        intro h; exact hzv (Option.some.inj h).symm
    · obtain ⟨a, ha, hh⟩ := h2 (by omega)
      rw [hh]
      intro h
      cases h
      exact hPL _ ha (List.mem_toFinset.1 hzL)
  · simp [armList_length]; ring

/-- **Routes are injective** (forest.md §4: "a route uses just one chord"). -/
lemma hRoute_inj {v : V} {l : List V} (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj)
    {x y x' y' : V} (he : s(x, y) ∈ Aset G (v :: l)) (hx : Own G (v :: l) x)
    (hy : ¬ Own G (v :: l) y) (he' : s(x', y') ∈ Aset G (v :: l)) (hx' : Own G (v :: l) x')
    (hy' : ¬ Own G (v :: l) y')
    (h : hRoute (oforest G (v :: l)) (v :: l) x y (depth G (v :: l).toFinset x)
        (depth G (v :: l).toFinset y) =
      hRoute (oforest G (v :: l)) (v :: l) x' y' (depth G (v :: l).toFinset x')
        (depth G (v :: l).toFinset y')) : x = x' ∧ y = y' := by
  classical
  have hF := oforest_spec (G := G) hC
  set L := v :: l with hL
  set F := oforest G L
  set f := fun z => (F z).getD z
  have hxr : Rooted G L.toFinset x := (mem_Aset.1 he).2.1 x (Sym2.mem_mk_left x y)
  have hyr : Rooted G L.toFinset y := (mem_Aset.1 he).2.1 y (Sym2.mem_mk_right x y)
  have hxr' : Rooted G L.toFinset x' := (mem_Aset.1 he').2.1 x' (Sym2.mem_mk_left x' y')
  have hyr' : Rooted G L.toFinset y' := (mem_Aset.1 he').2.1 y' (Sym2.mem_mk_right x' y')
  -- the owned part of the route is the arm of `x`
  have hfilt : ∀ (a b : V), Rooted G L.toFinset a → Rooted G L.toFinset b → Own G L a →
      ¬ Own G L b →
      ((armList F b (depth G L.toFinset b)).reverse ++ armList F a (depth G L.toFinset a) ++ L).filter
        (fun z => decide (Own G L z ∧ z ∉ L.toFinset)) = armList F a (depth G L.toFinset a) := by
    intro a b ha hb hoa hob
    obtain ⟨-, -, hXo⟩ := armList_spec hF.1 ha
    rw [List.filter_append, List.filter_append]
    have h1 : ((armList F b (depth G L.toFinset b)).reverse).filter
        (fun z => decide (Own G L z ∧ z ∉ L.toFinset)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      simp only [decide_eq_true_eq, not_and, not_not]
      intro ho
      exfalso
      obtain ⟨i, hi, rfl⟩ := (mem_armList F b _ z).1 (List.mem_reverse.1 hz)
      obtain ⟨e, -, -⟩ := arm_spec hF.1 hb i hi.le
      rw [← e] at ho; exact hob ((arm_own hF hb i hi.le).1 ho)
    have h2 : (armList F a (depth G L.toFinset a)).filter
        (fun z => decide (Own G L z ∧ z ∉ L.toFinset)) = armList F a (depth G L.toFinset a) := by
      rw [List.filter_eq_self]
      intro z hz
      simp only [decide_eq_true_eq]
      refine ⟨?_, hXo z hz⟩
      obtain ⟨i, hi, rfl⟩ := (mem_armList F a _ z).1 hz
      obtain ⟨e, -, -⟩ := arm_spec hF.1 ha i hi.le
      rw [← e]; exact (arm_own hF ha i hi.le).2 hoa
    have h3 : L.filter (fun z => decide (Own G L z ∧ z ∉ L.toFinset)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      simp [List.mem_toFinset.2 hz]
    rw [h1, h2, h3]; simp
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [hRoute] at h1 h2
  have hX : armList F x (depth G L.toFinset x) = armList F x' (depth G L.toFinset x') := by
    have := congrArg (fun σ => σ.filter (fun z => decide (Own G L z ∧ z ∉ L.toFinset))) h1
    rwa [hfilt x y hxr hyr hx hy, hfilt x' y' hxr' hyr' hx' hy'] at this
  have hY : armList F y (depth G L.toFinset y) = armList F y' (depth G L.toFinset y') := by
    rw [List.append_assoc, List.append_assoc, hX] at h1
    exact List.reverse_inj.1 (List.append_cancel_right h1)
  have hlx : depth G L.toFinset x = depth G L.toFinset x' := by
    have := congrArg List.length hX; rwa [armList_length, armList_length] at this
  have hly : depth G L.toFinset y = depth G L.toFinset y' := by
    have := congrArg List.length hY; rwa [armList_length, armList_length] at this
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (depth G L.toFinset x) with h0 | hpos
    · have e1 := own_mem_head hN hx (mem_of_depth_zero hxr h0)
      have e2 := own_mem_head hN hx' (mem_of_depth_zero hxr'
        (show depth G L.toFinset x' = 0 by omega))
      rw [e1, e2]
    · have := congrArg List.head? hX
      rwa [armList_head F x hpos, armList_head F x' (by omega), Option.some.injEq] at this
  · rcases Nat.eq_zero_or_pos (depth G L.toFinset y) with h0 | hpos
    · have hry' : depth G L.toFinset y' = 0 := by omega
      rw [h0, hry'] at h2
      simpa using h2
    · have := congrArg List.head? hY
      rwa [armList_head F y hpos, armList_head F y' (by omega), Option.some.injEq] at this

end hroute

/-! ## [HBOUND] proved (from [EAR-TRAJ] (i)) -/

section hbound

variable {d : ℕ}

open Classical in
/-- **[HBOUND] proved** (forest.md §4: "All the routes contributing to `H_j` give disjoint future
first-repeat events under the bare law … Thus `Σ_u|B_j(u)|≤1`"): the routes are distinct failing
extensions of mass `d^{-(r(x)+r(y)+1)} = |w_j(e)|`, so [EAR-TRAJ] (i) bounds their total by
`Σ_m Pr(T = j+m+1 | 𝓕_j) ≤ 1`. -/
theorem hbound (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) : HBoundStmt d := by
  intro V _ _ P t w hw
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlv, hlen, hhead, -, -, -⟩ := bare_path_mass_spec P w bs hbs
  obtain ⟨l', hl'⟩ : ∃ l', barePath P w = bs.cur :: l' := by
    cases h : barePath P w with
    | nil => rw [h] at hhead; simp at hhead
    | cons a l' => rw [h] at hhead; simp at hhead; exact ⟨l', by rw [hhead]⟩
  have hN : (bs.cur :: l').Nodup := hl' ▸ hlv.2.1
  have hC : (bs.cur :: l').IsChain P.GS.Adj := hl' ▸ hlv.2.2
  have hlast : (bs.cur :: l').getLast? = some P.root := hl' ▸ hlv.1
  have hlenL : (bs.cur :: l').length = t + 1 := hl' ▸ hlen
  have hET := H_ear_traj P w hw
  rw [hl'] at hET ⊢
  set L := bs.cur :: l' with hL
  set G := P.GS
  set F := oforest G L
  -- the orientation of an `H_j` edge
  let ori : Sym2 V → V × V := fun e =>
    if h : OneOwn G L e then (h.choose, h.choose_spec.choose) else (bs.cur, bs.cur)
  have hori : ∀ e, OneOwn G L e →
      e = s((ori e).1, (ori e).2) ∧ Own G L (ori e).1 ∧ ¬ Own G L (ori e).2 := by
    intro e h
    simp only [ori, dif_pos h]
    exact h.choose_spec.choose_spec
  let rt : Sym2 V → List V × V := fun e =>
    hRoute F L (ori e).1 (ori e).2 (depth G L.toFinset (ori e).1) (depth G L.toFinset (ori e).2)
  set Hs := (Aset G L).filter (OneOwn G L) with hHs
  have hmemHs : ∀ e ∈ Hs, s((ori e).1, (ori e).2) ∈ Aset G L ∧ Own G L (ori e).1 ∧
      ¬ Own G L (ori e).2 ∧ e = s((ori e).1, (ori e).2) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨h1, h2, h3⟩ := hori e he.2
    exact ⟨h1 ▸ he.1, h2, h3, h1⟩
  have hinj : Set.InjOn rt Hs := by
    intro e he e' he' hee
    obtain ⟨a1, a2, a3, a4⟩ := hmemHs e he
    obtain ⟨b1, b2, b3, b4⟩ := hmemHs e' he'
    obtain ⟨hx, hy⟩ := hRoute_inj hN hC a1 a2 a3 b1 b2 b3 hee
    rw [a4, b4, hx, hy]
  set R := Hs.image rt with hRdef
  have hspec : ∀ e ∈ Hs, let σz := rt e
      σz.1.Nodup ∧ σz.1.IsChain G.Adj ∧ σz.1.getLast? = L.getLast? ∧ L <:+ σz.1 ∧
      σz.2 ∈ σz.1 ∧ (∀ a, σz.1.head? = some a → G.Adj a σz.2) ∧ σz.1.tail.head? ≠ some σz.2 ∧
      σz.1.length = depth G L.toFinset (ori e).1 + depth G L.toFinset (ori e).2 + L.length := by
    intro e he
    obtain ⟨a1, a2, a3, -⟩ := hmemHs e he
    exact hRoute_spec hN hC a1 a2 a3
  have hR : ∀ σz ∈ R, σz.1 ∈ liveSet G P.root ∧ L <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
      (∀ x, σz.1.head? = some x → G.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2 := by
    intro σz hσ
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hspec e he
    exact ⟨(Walks.mem_liveSet G).2 ⟨h3.trans hlast, h1, h2⟩, h4, h5, h6, h7⟩
  have hlagT := (hET R hR).1
  -- weights
  have hwt : ∀ e ∈ Hs, |edgeSign G L.toFinset d e| = ((d : ℝ)⁻¹) ^ ((rt e).1.length - t) := by
    intro e he
    obtain ⟨-, -, -, h4⟩ := hmemHs e he
    obtain ⟨-, -, -, -, -, -, -, hlen'⟩ := hspec e he
    have h4' := congrArg (edgeSign G L.toFinset d) h4
    rw [h4', hlen', hlenL]
    simp only [edgeSign, Sym2.lift_mk, abs_pow, abs_neg, abs_inv, Nat.abs_cast]
    congr 1; omega
  have hlenR : ∀ σz ∈ R, t + 1 ≤ σz.1.length ∧ σz.1.length ≤ Fintype.card V := by
    intro σz hσ
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨h1, -, -, h4, -, -, -, -⟩ := hspec e he
    exact ⟨hlenL ▸ h4.length_le, h1.length_le_card⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := R) (t := range (Fintype.card V))
    (g := fun σz => σz.1.length - t - 1) (fun σz hσ => by
      have := hlenR σz hσ; exact Finset.mem_range.2 (by omega))
    (fun σz => ((d : ℝ)⁻¹) ^ (σz.1.length - t))
  have hfil : ∀ m, R.filter (fun σz => σz.1.length - t - 1 = m) =
      R.filter (fun σz => σz.1.length = t + m + 1) := by
    intro m
    refine Finset.filter_congr fun σz hσ => ?_
    have := hlenR σz hσ; omega
  calc ∑ e ∈ Hs, |edgeSign G L.toFinset d e|
      = ∑ e ∈ Hs, ((d : ℝ)⁻¹) ^ ((rt e).1.length - t) := Finset.sum_congr rfl hwt
    _ = ∑ σz ∈ R, ((d : ℝ)⁻¹) ^ (σz.1.length - t) :=
        (Finset.sum_image (f := fun σz : List V × V => ((d : ℝ)⁻¹) ^ (σz.1.length - t)) hinj).symm
    _ = ∑ m ∈ range (Fintype.card V), ∑ σz ∈ R.filter (fun σz => σz.1.length = t + m + 1),
          ((d : ℝ)⁻¹) ^ (m + 1) := by
        rw [← hfib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hfil m]
        refine Finset.sum_congr rfl fun σz hσ => ?_
        rw [(Finset.mem_filter.1 hσ).2]; congr 1; omega
    _ ≤ ∑ m ∈ range (Fintype.card V), bareLagT P m t w :=
        Finset.sum_le_sum fun m _ => hlagT m
    _ = P.bareSurv 0 t w - P.bareSurv (Fintype.card V) t w := by
        unfold bareLagT
        exact Finset.sum_range_sub' (fun m => P.bareSurv m t w) _
    _ ≤ 1 := by
        have h0 : P.bareSurv 0 t w = 1 := by
          show P.bareInd t w = 1
          unfold DirectedProblem.bareInd; rw [if_pos hw]
        have := (P.bareSurv_bounds hd (Fintype.card V) t w).1
        linarith

end hbound

/-! ## [OBSMULT] proved -/

section obsmult

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma depth_lt_card {X : Finset V} {x : V} (hx : Rooted G X x) : depth G X x < Fintype.card V := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hx
  have h1 := depth_le_walk hi p.bypass
  have h2 := (Walk.bypass_isPath p).length_lt
  omega

lemma edgeDepth_le {X : Finset V} {e : Sym2 V} {x : V} (hx : x ∈ e) :
    edgeDepth G X e ≤ depth G X x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- The depth sum of an edge. -/
noncomputable def dsum (X : Finset V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y => depth G X x + depth G X y, fun _ _ => Nat.add_comm _ _⟩ e

lemma dsum_mono {X Y : Finset V} (hXY : X ⊆ Y) {e : Sym2 V} (he : ∀ x ∈ e, Rooted G X x) :
    dsum (G := G) Y e ≤ dsum (G := G) X e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [dsum, Sym2.lift_mk]
    have := depth_mono (G := G) hXY (he x (Sym2.mem_mk_left x y))
    have := depth_mono (G := G) hXY (he y (Sym2.mem_mk_right x y))
    omega

lemma dsum_range {X : Finset V} {e : Sym2 V} (hadj : e ∈ G.edgeSet) (he : ∀ x ∈ e, Rooted G X x) :
    dsum (G := G) X e = 2 * edgeDepth G X e ∨ dsum (G := G) X e = 2 * edgeDepth G X e + 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [dsum, edgeDepth, Sym2.lift_mk]
    have hxy : G.Adj x y := hadj
    have h1 := depth_adj hxy (he y (Sym2.mem_mk_right x y))
    have h2 := depth_adj hxy.symm (he x (Sym2.mem_mk_left x y))
    omega

/-- An affected edge has a strictly smaller depth sum after the step. -/
lemma dsum_step {v u : V} {l : List V} (huv : G.Adj u v) {e : Sym2 V}
    (he : ∀ x ∈ e, Rooted G (v :: l).toFinset x) (haff : ∃ x ∈ e, x ∈ Dset G (v :: l) u) :
    dsum (G := G) (u :: v :: l).toFinset e < dsum (G := G) (v :: l).toFinset e := by
  have F := stepFacts (l := l) huv
  obtain ⟨z, hz, hzD⟩ := haff
  have hzD' := (mem_Dset.1 hzD).2
  induction e using Sym2.ind with
  | _ x y =>
    simp only [dsum, Sym2.lift_mk]
    have hx := F.le x (he x (Sym2.mem_mk_left x y))
    have hy := F.le y (he y (Sym2.mem_mk_right x y))
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega

open Classical in
/-- **[OBSMULT] proved** (forest.md §4: "For any fixed old edge and depth `r`, at most two live steps
can count it in `E_j`, since the sum of endpoint depths is `2r` or `2r+1` and strictly decreases
when affected. Thus (F10) pays for the obstructed terms."). -/
theorem obsmult {d : ℕ} (hd : 2 ≤ d) : ObsMultStmt d := by
  intro V _ _ G L hN hC
  set t := L.length - 1 with ht
  -- the step sets
  let S : ℕ → Finset (Sym2 V) := fun j => match L.drop (t - 1 - j) with
    | u :: l => (Excl G l u).filter (Obstructed G l (oforest G l))
    | [] => ∅
  have hsplit : ∀ j, j < t → ∃ u v l', L.drop (t - 1 - j) = u :: v :: l' ∧
      L.drop (t - j) = v :: l' := by
    intro j hj
    obtain ⟨a, b, rest, h1, h2⟩ := drop_cons2 L (t - 1 - j) (by omega)
    exact ⟨a, b, rest, h1, by rw [show t - j = t - 1 - j + 1 by omega]; exact h2⟩
  have hd1 : 1 ≤ d := by omega
  set n := L.length - 1
  have hLHS : ∑ j ∈ range n, obsPartL G d (L.drop (L.length - 2 - j)) =
      ∑ j ∈ range t, ∑ e ∈ S j, |edgeSign G (L.drop (t - j)).toFinset d e| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    obtain ⟨u, v, l', h1, h2⟩ := hsplit j hj'
    have e1 : L.length - 2 - j = t - 1 - j := by omega
    simp only [S]
    rw [e1, h1, h2]
    rfl
  rw [hLHS]
  -- pass to pairs
  set T : Finset (ℕ × Sym2 V) := (range t ×ˢ univ).filter (fun je => je.2 ∈ S je.1) with hT
  have hpair : ∑ j ∈ range t, ∑ e ∈ S j, |edgeSign G (L.drop (t - j)).toFinset d e| =
      ∑ je ∈ T, |edgeSign G (L.drop (t - je.1)).toFinset d je.2| := by
    rw [hT, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext e; simp
  rw [hpair]
  set φ : ℕ × Sym2 V → Sym2 V × ℕ := fun je => (je.2, edgeDepth G (L.drop (t - je.1)).toFinset je.2)
  set O := (univ ×ˢ range (Fintype.card V + 1)).filter (ObsPair G L) with hO
  -- facts on a pair
  have hT_spec : ∀ je ∈ T, ∃ u v l', L.drop (t - 1 - je.1) = u :: v :: l' ∧
      L.drop (t - je.1) = v :: l' ∧ je.2 ∈ Excl G (v :: l') u ∧
      Obstructed G (v :: l') (oforest G (v :: l')) je.2 := by
    intro je hje
    simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hje
    obtain ⟨u, v, l', h1, h2⟩ := hsplit je.1 hje.1.1
    have h3 := hje.2
    simp only [S, h1] at h3
    rw [Finset.mem_filter] at h3
    exact ⟨u, v, l', h1, h2, h3.1, h3.2⟩
  have hmaps : ∀ je ∈ T, φ je ∈ O := by
    intro je hje
    obtain ⟨u, v, l', h1, h2, hex, hob⟩ := hT_spec je hje
    have hjt : je.1 < t := by
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hje; exact hje.1.1
    have hNl : (v :: l').Nodup := h2 ▸ hN.sublist (List.drop_sublist _ L)
    have hCl : (v :: l').IsChain G.Adj := h2 ▸ hC.drop _
    have hFb := (oforest_spec hCl).1
    have hch := (Finset.mem_filter.1 hex).1
    have hrt : ∀ x ∈ je.2, Rooted G (v :: l').toFinset x := by
      have := (Finset.mem_filter.1 hch).1
      simp only [chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2.1
    simp only [hO, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, φ]
    refine ⟨?_, je.1, by omega, oforest G (v :: l'), ?_⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ je.2 := ⟨_, Sym2.out_fst_mem je.2⟩
      have h := depth_lt_card (hrt x hx)
      have h' := edgeDepth_le (G := G) (X := (v :: l').toFinset) hx
      rw [h2]; omega
    · have hpre : prefixAt L je.1 = v :: l' := by
        rw [prefixAt, ← h2]
      rw [hpre]
      exact ⟨hFb, hch, by rw [h2], hob⟩
  -- fibres have at most two elements
  have hfib : ∀ p ∈ O, ((T.filter (fun je => φ je = p)).card : ℝ) ≤ 2 := by
    intro p _
    have hcard : (T.filter (fun je => φ je = p)).card ≤ ({2 * p.2, 2 * p.2 + 1} : Finset ℕ).card := by
      refine Finset.card_le_card_of_injOn
        (fun je => dsum (G := G) (L.drop (t - je.1)).toFinset je.2) ?_ ?_
      · intro je hje
        have hje' := Finset.mem_filter.1 hje
        obtain ⟨u, v, l', h1, h2, hex, -⟩ := hT_spec je hje'.1
        have hch := (Finset.mem_filter.1 hex).1
        have hc := (Finset.mem_filter.1 (Finset.mem_filter.1 hch).1).2
        simp only [IsChord] at hc
        have hr := dsum_range (G := G) hc.1 (h2 ▸ hc.2.1)
        have hp : p = (je.2, edgeDepth G (L.drop (t - je.1)).toFinset je.2) := hje'.2.symm
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rw [hp]
        rw [h2] at hr ⊢
        exact hr
      · intro je hje je' hje' hee
        have hje1 := Finset.mem_filter.1 hje
        have hje1' := Finset.mem_filter.1 hje'
        have he2 : je.2 = je'.2 := by
          have := hje1.2.trans hje1'.2.symm
          simp only [φ, Prod.mk.injEq] at this; exact this.1
        -- strict decrease of the depth sum along affected steps
        have key : ∀ a b : ℕ × Sym2 V, a ∈ T → b ∈ T → a.2 = b.2 → a.1 < b.1 →
            dsum (G := G) (L.drop (t - b.1)).toFinset b.2 <
              dsum (G := G) (L.drop (t - a.1)).toFinset a.2 := by
          intro a b ha hb hab hlt
          obtain ⟨u, v, l', h1, h2, hex, -⟩ := hT_spec a ha
          have hCl : (v :: l').IsChain G.Adj := h2 ▸ hC.drop _
          have huv : G.Adj u v := by
            have := hC.drop (t - 1 - a.1); rw [h1] at this
            exact (List.isChain_cons_cons.1 this).1
          have hexm := Finset.mem_filter.1 hex
          have hc := (Finset.mem_filter.1 (Finset.mem_filter.1 hexm.1).1).2
          have hrt : ∀ x ∈ a.2, Rooted G (v :: l').toFinset x := hc.2.1
          have hstep := dsum_step (G := G) huv hrt hexm.2.1
          have hsub : (L.drop (t - 1 - a.1)).toFinset ⊆ (L.drop (t - b.1)).toFinset := by
            intro z hz
            rw [List.mem_toFinset] at hz ⊢
            have hbt : b.1 < t := by
              simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
              exact hb.1.1
            have e : L.drop (t - 1 - a.1) = (L.drop (t - b.1)).drop (t - 1 - a.1 - (t - b.1)) := by
              rw [List.drop_drop]; congr 1; omega
            rw [e] at hz
            exact List.mem_of_mem_drop hz
          have hrt' : ∀ x ∈ a.2, Rooted G (L.drop (t - 1 - a.1)).toFinset x := by
            intro x hx; rw [h1, List.toFinset_cons]
            exact rooted_mono (Finset.subset_insert _ _) (hrt x hx)
          have hm := dsum_mono (G := G) hsub hrt'
          rw [h1] at hm
          rw [← hab, h2]
          omega
        rcases lt_trichotomy je.1 je'.1 with h | h | h
        · exact absurd hee (ne_of_gt (key je je' hje1.1 hje1'.1 he2 h))
        · exact Prod.ext h he2
        · exact absurd hee (ne_of_lt (key je' je hje1'.1 hje1.1 he2.symm h))
    have h2 : ({2 * p.2, 2 * p.2 + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    exact_mod_cast hcard.trans h2
  -- conclude
  have hle : ∀ je ∈ T, |edgeSign G (L.drop (t - je.1)).toFinset d je.2| ≤
      ((d : ℝ)⁻¹) ^ (2 * (φ je).2) := fun je _ => abs_edgeSign_le _ _ hd1 _
  have hfw := Finset.sum_fiberwise_of_maps_to' (s := T) (t := O) (g := φ) hmaps
    (fun p => ((d : ℝ)⁻¹) ^ (2 * p.2))
  calc ∑ je ∈ T, |edgeSign G (L.drop (t - je.1)).toFinset d je.2|
      ≤ ∑ je ∈ T, ((d : ℝ)⁻¹) ^ (2 * (φ je).2) := Finset.sum_le_sum hle
    _ = ∑ p ∈ O, ∑ je ∈ T.filter (fun je => φ je = p), ((d : ℝ)⁻¹) ^ (2 * p.2) := hfw.symm
    _ ≤ ∑ p ∈ O, 2 * ((d : ℝ)⁻¹) ^ (2 * p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib p hp) (by positivity)
    _ = 2 * obsSum G d L := by rw [← Finset.mul_sum]; rfl

end obsmult

end core_of_f10_aux

end N
end SCForest
end CritFPTAS
