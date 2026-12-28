import CritFPTAS.SCForestCharge

/-!
# SC-FOREST (obligation `scforest`): node definitions and node-statement propositions (sorry-free)

v2 (statement review, 2026-12-23). Design report: `formalization/reports/SCFOREST-design.md`
(§10: statement review and changes; §11: the parallel proving plan).

This module contains every definition that the frozen node statements of `SCForestNodes.lean` use.
Node provers therefore import only sorry-free modules (`LOCAL_WORKFLOW.md` §4c). The API of the
obligation is `SCForestDefs` → `SCForestCharge` → `SCForestDefsNodes`, all sorry-free. Provers may
also import the two proved helper-node files `SCForestN_condE_path` and `SCForestN_rev_charge`, and
the WALKS-15 bridge `SCForestBridge`.

## Moved verbatim from `SCForestNodes.lean` v1 (bodies unchanged)

* the prefix quantities `crowdQ`, `sameQ`, `shortQ`, `midQ`, `foreRemQ`, `crowdRemQ`, `signedQ`,
  `fullWQ`, `depth0Q`, `fullSQ`, `obsQ`;
* the charged node statements `F1Stmt`, `SameStmt`, `F8Stmt`, `F10Stmt`, `Depth0Stmt`, `CoreStmt`,
  `SignedStmt`;
* `SlotMeas` ([BARE-MARKOV]) and `revPsi` ([REV-CHARGE]);
* the proved lemmas `crowdW_mono` and `charged_absorb`.

## New in v2

* `lowQ` and the proved split `lowW_le_split` (`W^{low}_h ≤ sameW + shortW 1 h`). Together they give
  the new bundle conjunct of the statement review.
* Propositions for node statements that other nodes take as hypotheses (the `may_assume` edges of
  the plan, report §11):
  - `RouteMassStmt`: [ROUTE-MASS] `cond_path_mass` at `V : Type`;
  - `ShortStmt`: [F-SHORT] at every `K`;
  - the statements of the new helper nodes: `EarTrajStmt` ([EAR-TRAJ]), `PrefMaxStmt` ([PREF-MAX]),
    `ExtFullStmt` ([EXT-FULL], with the parent maps `extToFull`, `fullToExt`, `asgOfFull`),
    `CoreParentStmt` ([CORE-PARENT]) and `AltMartStmt` ([CORE-ALT]).

Every proposition here is a fixed statement on concrete objects. None is assumed anywhere in the
obligation except as an explicit node hypothesis that the final assembly discharges.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

open Finset Walks SimpleGraph SCGreen

/-! ## The prefix quantities -/

section quantities

variable (d : ℕ)

/-- `W_h` of the exterior forest (forest.md §2). -/
noncomputable def crowdQ : PQ d ExtData := fun _V _ _ P l a h => crowdW (exH P l) (exX P l) d a.1 h

/-- Same-owner chords (forest.md §1). -/
noncomputable def sameQ : PQ d ExtData := fun _V _ _ P l a _ => sameW (exH P l) (exX P l) d a.1 a.2

/-- Short ears (forest.md §2.1). -/
noncomputable def shortQ (K : ℕ) : PQ d ExtData := fun _V _ _ P l a h =>
  shortW (exH P l) (exX P l) d a.1 a.2 K h

/-- Middle-pivot ears (forest.md §2.2). -/
noncomputable def midQ (C₂ : ℝ) : PQ d ExtData := fun _V _ _ P l a h =>
  midW (exH P l) (exX P l) P.GS d l a.1 a.2 C₂ h

/-- Remaining forecasts minus the unpaid remainder (forest.md §2.3). -/
noncomputable def foreRemQ (C₂ : ℝ) (K₁ : ℕ) (C' ε : ℝ) (A : ℕ) : PQ d ExtData :=
  fun _V _ _ P l a h => foreW (exH P l) (exX P l) P.GS d l a.1 a.2 C₂ K₁ h -
    C' * remW (exH P l) (exX P l) d a.1 ε A h

/-- `W_h` minus the unpaid remainder. -/
noncomputable def crowdRemQ (C' ε : ℝ) (A : ℕ) : PQ d ExtData := fun _V _ _ P l a h =>
  crowdW (exH P l) (exX P l) d a.1 h - C' * remW (exH P l) (exX P l) d a.1 ε A h

/-- `|Σ_{E°} a^{r(x)+r(y)+1}|` (forest.md (F11)). -/
noncomputable def signedQ : PQ d ExtData := fun _V _ _ P l a _ =>
  |signedE (exH P l) (exX P l) d a.1|

/-- `W_h(t)` of a full tree (forest.md (F8)). -/
noncomputable def fullWQ : PQ d FullData := fun _V _ _ P l par h => fullW P.GS d l par h

/-- The number of depth-zero chords of a full tree. -/
noncomputable def depth0Q : PQ d FullData := fun _V _ _ P l par _ => depth0Count P.GS l par

/-- `|S_t|` (forest.md §4). -/
noncomputable def fullSQ : PQ d FullData := fun _V _ _ P l par _ => |fullS P.GS d l par|

/-- The left side of (F10). -/
noncomputable def obsQ : PQ d (fun _ => Unit) := fun _V _ _ P l _ _ => obsSum P.GS d l

end quantities

/-! ## Node statements as propositions (the DAG edges) -/

/-- (F1) in charged form (forest.md Proposition 2). -/
def F1Stmt (d : ℕ) : Prop := Charged d (extAdm d) (fun h => (h : ℝ)) (crowdQ d)

/-- Forest §1 same-owner chords in charged form. -/
def SameStmt (d : ℕ) : Prop := Charged d (extAdm d) (fun _ => 1) (sameQ d)

/-- (F8) in charged form. -/
def F8Stmt (d : ℕ) : Prop :=
  ∃ A : ℕ, Charged d (fullAdm d) (fun h => ((h : ℝ) + 1) ^ A) (fullWQ d)

/-- (F10) in charged form. -/
def F10Stmt (d : ℕ) : Prop := Charged d (noAdm d) (fun _ => 1) (obsQ d)

/-- Depth-zero chords in charged form. -/
def Depth0Stmt (d : ℕ) : Prop := Charged d (fullAdm d) (fun _ => 1) (depth0Q d)

/-- `|S_t|` in charged form. -/
def CoreStmt (d : ℕ) : Prop := Charged d (fullAdm d) (fun _ => 1) (fullSQ d)

/-- (F11) in charged form. -/
def SignedStmt (d : ℕ) : Prop := Charged d (extAdm d) (fun _ => 1) (signedQ d)

/-- `Σ_{r_e ≤ h} d^{-2 r_e}` over all chords of the exterior forest (v2). -/
noncomputable def lowQ (d : ℕ) : PQ d ExtData := fun _V _ _ P l a h =>
  lowW (exH P l) (exX P l) d a.1 h

/-! ## Helper definitions of [BARE-MARKOV] and [REV-CHARGE] (moved verbatim from v1) -/

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- A functional of words that depends only on the selected slots `π_s(i_s)` of the letters (the
bare walk, its path, its failure data and its forecasts are such functionals). -/
def SlotMeas (F : Fn d) : Prop :=
  ∀ (s : ℕ) (w w' : Word d s), (∀ i, (w i).1 (w i).2 = (w' i).1 (w' i).2) → F s w = F s w'

/-- The functional `Ψ` of the reversed walk evaluated on the reversal of a forward path
`l = [v_{t+1}, v_t, …, v_0]`: the reversed walk starts at `v_{t+1}`, steps to `v_t` and is the bare
walk of `revProblem P (v_{t+1}, v_t)` with path `[v_0, …, v_t]` (newest first). -/
noncomputable def revPsi (Ψ : DirectedProblem V d → List V → ℝ) : List V → ℝ
  | v :: u :: rest =>
    if h : P.GS.Adj v u then Ψ (revProblem P ⟨h.1, h.2.2⟩) (v :: u :: rest).reverse.dropLast else 0
  | _ => 0

end helpers

/-! ## Proved lemmas (moved verbatim from the v1 assemblies) -/

/-- `W_h` is nondecreasing in `h`. -/
lemma crowdW_mono {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (d : ℕ) (par : V → Option V) {h h' : ℕ} (hh : h ≤ h') :
    crowdW H X d par h ≤ crowdW H X d par h' := by
  classical
  unfold crowdW
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hc : Crowded H X par h e
  · have hc' : Crowded H X par h' e := by
      obtain ⟨f, hf, hfe, a, ha, b, hb, p, hp⟩ := hc
      exact ⟨f, hf, hfe, a, ha, b, hb, p, hp.trans hh⟩
    rw [if_pos hc, if_pos hc']
  · rw [if_neg hc]; split_ifs <;> positivity

/-- **Absorption in charged form** (forest.md §2.3, last paragraph). -/
theorem charged_absorb {d : ℕ} (hd : 2 ≤ d) {C' ε : ℝ} {A : ℕ} (hC' : 0 ≤ C')
    (htail : ∀ R : ℕ, C' * ∑ m ∈ (range R).filter (fun m => 2 * A < m),
      ((d : ℝ)⁻¹) ^ (ε * (m : ℝ) / 2) * (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ 1 / 2)
    (h : Charged d (extAdm d) (fun h => (h : ℝ) + 1) (crowdRemQ d C' ε A)) : F1Stmt d := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := h
  refine ⟨c, C₁, 4 * C₂, hc, by positivity, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hl a ha h hh => ?_⟩
  have hZ1 := hZ.1 w
  have key := absorb (W := fun k => crowdW (exH P (barePath P (wpre w t ht)))
      (exX P (barePath P (wpre w t ht))) d a.1 k) (a := C₂ * Z w) (C' := C') (x := (d : ℝ)⁻¹)
    (ε := ε) (R := Fintype.card V + 1) (A := A)
    (fun k => crowdW_nonneg _ _ d a.1 k)
    ⟨_, fun k => crowdW_le_card _ _ (by omega) a.1 k⟩ (by positivity) hC'
    (inv_nonneg.2 (Nat.cast_nonneg _)) (htail _) (fun k hk => ?_) h hh
  · simp only [crowdQ]
    have : 4 * (C₂ * Z w) * (h : ℝ) = 4 * C₂ * (h : ℝ) * Z w := by ring
    linarith
  · have := B w t ht hl a ha k hk
    simp only [crowdRemQ, remW] at this
    linarith

/-! ## v2: low chords -/

/-- **Low chords split** (v2): every chord with `r_e ≤ h` is a same-owner chord or a short ear at
`K = 1` (`shortW` requires `¬ SameOwner ∧ r_e ≤ 1·h`). -/
theorem lowW_le_split {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (d : ℕ) (par : V → Option V) (asg : V → V) (h : ℕ) :
    lowW H X d par h ≤ sameW H X d par asg + shortW H X d par asg 1 h := by
  classical
  unfold lowW sameW shortW
  rw [← Finset.sum_filter_add_sum_filter_not
    ((chords H X par).filter (fun e => edgeDepth H X e ≤ h)) (SameOwner H X par asg)]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, one_mul]
    tauto

/-! ## v2: propositions for node statements used as hypotheses (plan `may_assume` edges) -/

/-- [ROUTE-MASS] `cond_path_mass` (frozen in `SCForestNodes.lean`) as a proposition at `V : Type`; the
hypothesis `2 ≤ d` of the node is supplied when the proposition is discharged. -/
def RouteMassStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Φ : List V → ℝ) (m : ℕ)
    {j : ℕ} (u : Word d j), (P.bareRun u).isSome = true →
      condE (fun _ w => if (P.bareRun w).isSome then Φ (barePath P w) else 0) m j u =
        ∑ σ ∈ (liveSet P.GS P.root).filter
            (fun σ => σ.length = j + m + 1 ∧ barePath P u <:+ σ),
          ((d : ℝ)⁻¹) ^ m * Φ σ

/-- [F-SHORT] `short_charged` (frozen in `SCForestNodes.lean`) at every `K`. -/
def ShortStmt (d : ℕ) : Prop :=
  ∀ K : ℕ, Charged d (extAdm d) (fun h => (h : ℝ) + 1) (shortQ d K)

/-- **[EAR-TRAJ] Prescribed failing trajectories** (forest.md §1: "on each realized path each event
can occur for at most one `j`"; §2.1: "Given `j`, the ear specifies one attempted trajectory of mass
`d^{-N}`, first failing on the terminal pivot. It is disjoint from other such events up to bounded
multiplicity"; statement review v2: "a path between different pivots or roots maps to a bare
first-failure trajectory"). From a bare-live history `u` at time `j`, a *failing extension* is a pair
`(σ, z)`: a live list `σ` of `G[S]` from the root that extends the current path `barePath P u`, and a
vertex `z ∈ σ` adjacent to the head of `σ` that is not its predecessor. The bare walk follows `σ` and
then selects the slot of `z` (a repeat, so the walk fails at move `|σ|` with `I = pivIdx σ z`) with
conditional probability exactly `d^{-(|σ| - j)}`, and these events are disjoint for distinct pairs.
Hence (i) at a fixed number `m + 1` of moves after `j` the masses add up to at most the first-failure
forecast `Pr(T = j+m+1 | 𝓕_j) = bareLagT P m j u`; (ii) at a fixed repeat index `I = j + a` they add
up to at most the forecast `fcast n (lagIInd P a) j u` at every final horizon `n ≥ |σ|`. -/
def EarTrajStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j),
    (P.bareRun u).isSome = true →
    ∀ R : Finset (List V × V),
      (∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2) →
      (∀ m : ℕ, ∑ _σz ∈ R.filter (fun σz => σz.1.length = j + m + 1), ((d : ℝ)⁻¹) ^ (m + 1) ≤
          bareLagT P m j u) ∧
      (∀ a n : ℕ, ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n),
          ((d : ℝ)⁻¹) ^ (σz.1.length - j) ≤ fcast n (lagIInd P a) j u)

/-- **[PREF-MAX] Suprema over prefixes** (forest.md line 3: "We may maximize over polynomially many
such charges by summing their exponential moments"; §1: "Sum the exponential estimates over lengths
`t ≤ n`"; report R-4). If a nonnegative functional `Φ` of the bare path has exponential moment at
most `K` on the bare-live words of every length, then its running maximum over the bare-live
prefixes of a word of any length `N` has exponential moment at most `1 + |S| K`: a bare-live prefix
has length `< |S|`. (The list-model analogue is WALKS-15 `Walks.stopE_supPref_le`.) -/
def PrefMaxStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Φ : List V → ℝ) {c K : ℝ},
    0 ≤ c → (∀ l, 0 ≤ Φ l) →
    (∀ t : ℕ, ∑ w : Word d t,
      (if (P.bareRun w).isSome then mass d t * Real.exp (c * Φ (barePath P w)) else 0) ≤ K) →
    ∀ N : ℕ, ∑ w : Word d N, mass d N *
        Real.exp (c * liveMax P.bareLiveP (fun _ w' => Φ (barePath P w')) N w) ≤
      1 + (P.S.card : ℝ) * K

section extfull

variable {V : Type*} [DecidableEq V]

/-- The full parent map built from an exterior forest and an assignment: every exterior root's parent
is its assigned pivot (forest.md §4 last paragraph, "the full tree is the exterior forest with every
root's parent its assigned pivot, plus the spine"). -/
def extToFull (X : Finset V) (par : V → Option V) (asg : V → V) : V → Option V :=
  fun x => if x ∈ X then some (asg x) else par x

/-- The exterior forest of a full forest: the root–pivot edges are cut. -/
def fullToExt (X : Finset V) (par : V → Option V) : V → Option V :=
  fun x => if x ∈ X then none else par x

/-- The assignment read off a full forest: an exterior root is assigned to its parent pivot. -/
def asgOfFull (par : V → Option V) : V → V := fun x => (par x).getD x

end extfull

/-- **[EXT-FULL] The exterior/full dictionary** (forest.md line 3: "The depth `r(x)` of an exterior
vertex is its distance to the nearest root in `H`, hence `dist_G(x,P_t)=r(x)+1`"; §3: "All other pairs
at distance at most `h` have a witnessing connector outside the spine, where depths differ from the
exterior convention by one"; §4: "Multiply the remaining sum by `d²` to change depth conventions";
report R-5). At a path `l` with vertex set `vs` (`H = G[S] − vs`, `X = N(vs) ∖ vs`), for vertices off
`vs`: (1) rootedness in `H` from `X` and in `G[S]` from `vs` agree; (2) the full depth is the exterior
depth plus one. (3) An exterior forest plus an assignment gives a full forest (`extToFull`). (4) A
full forest gives an exterior forest (`fullToExt`) and an assignment (`asgOfFull`). (5) For a full
forest and an exterior forest that agree off `X`, the exterior chords are exactly the full chords
with both endpoints off `vs`. -/
def ExtFullStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V),
    (∀ x, x ∉ l.toFinset → (Rooted (exH P l) (exX P l) x ↔ Rooted P.GS l.toFinset x)) ∧
    (∀ x, x ∉ l.toFinset → Rooted (exH P l) (exX P l) x →
      depth P.GS l.toFinset x = depth (exH P l) (exX P l) x + 1) ∧
    (∀ (par : V → Option V) (asg : V → V), IsBFSForest (exH P l) (exX P l) par →
      IsAssignment P.GS l.toFinset (exX P l) asg →
      IsBFSForest P.GS l.toFinset (extToFull (exX P l) par asg)) ∧
    (∀ par : V → Option V, IsBFSForest P.GS l.toFinset par →
      IsBFSForest (exH P l) (exX P l) (fullToExt (exX P l) par) ∧
        IsAssignment P.GS l.toFinset (exX P l) (asgOfFull par)) ∧
    (∀ parF parE : V → Option V, IsBFSForest P.GS l.toFinset parF →
      IsBFSForest (exH P l) (exX P l) parE → (∀ x, x ∉ exX P l → parF x = parE x) →
      ∀ e : Sym2 V, e ∈ chords (exH P l) (exX P l) parE ↔
        (e ∈ fullChords P.GS l parF ∧ ∀ x ∈ e, x ∉ l.toFinset))

/-- **[CORE-PARENT] `S_j` does not depend on the parents** (forest.md §4: "Changing the choice of
parents does not change `S_j`, since the contribution subtracted for each vertex outside the spine is
`a^{2r_j(x)}` and that for each spine edge is `a`"). For every graph and every list `l`, two
breadth-first forests from `V(l)` give the same full chord sum. -/
def CoreParentStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (par par' : V → Option V), IsBFSForest G l.toFinset par → IsBFSForest G l.toFinset par' →
      fullS G d l par = fullS G d l par'

/-- **[CORE-ALT] The alternating martingale lemma** (forest.md §4, from "(F13)" to "a charged bound for
`|Σ_{j=1}^t H_j|`, since consecutive terms enter with the same sign": "`|H_j+𝔼_jH_{j+1}| ≤ Ce_j` …
The sum of the `e_j` is charged by the bounded nonnegative increment estimate
`𝔼_j e^{−E_j} ≤ e^{−ce_j}`. For either `Y=H_{j+1}` or `Y=H_{j+1}²`, the conditional log moment of
`±θ(Y−𝔼_jY)` is bounded by `Cθ²Var_jH_{j+1}` … Take `θ` sufficiently small. Sum the second inequality of
(F13), telescope and absorb this latter term. The sum of variances is therefore charged."), abstracted
from the dynamic trees. Constants first (from `C₀`); then, for every prefix-closed liveness `live`
whose live histories have length `< n`, every `X` with `|X| ≤ 1`, vanishing off `live`, and every
`0 ≤ E ≤ C₀` (`E_j` is read on the prefix of length `j+1`) with `|X_j + 𝔼_j X_{j+1}| ≤ C₀ 𝔼_j E_j`
on live histories, there is at every horizon `N` one charge `Z` with
`|Σ_{j ≤ t} X_j| ≤ C₂ (Z + Σ_{j < t} E_j)` for all `t ≤ N`. (The second inequality of (F13) follows
from the first because `|X| ≤ 1`.) -/
def AltMartStmt (d : ℕ) : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧
    ∀ live : LiveP d, (∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) →
    ∀ n : ℕ, (∀ t (w : Word d t), live t w → t < n) →
    ∀ X E : Fn d, (∀ t (w : Word d t), |X t w| ≤ 1) → (∀ t (w : Word d t), ¬ live t w → X t w = 0) →
      (∀ t (w : Word d t), 0 ≤ E t w ∧ E t w ≤ C₀) →
      (∀ t (w : Word d t), live t w → |X t w + condE X 1 t w| ≤ C₀ * condE E 1 t w) →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ), t ≤ N →
          |∑ j ∈ range (t + 1), preVal X w j| ≤
            C₂ * (Z w + ∑ j ∈ range t, preVal E w (j + 1))

end SCForest
end CritFPTAS
