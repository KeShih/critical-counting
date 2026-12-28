import CritFPTAS.SCForestDefsNodes
import CritFPTAS.SCForestN_rev_charge
import CritFPTAS.ScaleMain

/-!
# SC-FOREST [F-FORE]: the sorry-free base of `fore_charged` (obligation `scforest`, round 2)

**Origin.** This module is the round-1 partial node file `SCForestN_fore_charged.lean` (1098 lines,
sha256 `88de3ad4476428065765820bd5b0ee8f788e8bf6320039b5af9b2a884f6429f5`) with its last 39 lines
(the `sorry`'d node theorem `N.fore_charged` and its alias `fore_charged_proof`) removed. Every other
line after the module docstring is **verbatim** (definitions, lemma statements and proofs unchanged);
only this module docstring is new. Split by the round-2 planner (report `SCFOREST-design.md` §15) so
that the definitions `foreFE`, `foreCounted`, `forePsi`, `NBChain`, `foreF6`, `foreTest`, `foreT`,
`foreFailVal`, `foreFailAt`, `foreZs`, `foreY`, the statement `ForeDetStmt` and the proved reduction
`fore_charged_of_det` live in a sorry-free module that sub-node provers can import.

Source (forest.md §2.3): "Call a departure `j` successful if … (F6) … Only count successful
departures with no later successful departure `j'` satisfying `D=(j'−j)/2>Ah` … There are at most
`2Ah+1` counted successes on any realized walk. Thus the sum of the conditional probabilities of
counted success at each departure, given its history, is at most `ChZ` … On the actual pivot prefix
charge each remaining ear to its prescribed forecast … Consider any unpaid ear … (F7) … Combine the
two orientations." With `CORRECTIONS.md` R-P11 (`A` large enough that `w'` lies beyond `e`).

## Contents (all sorry-free, round 1 prover)

* `fore_traj`: prescribed-trajectory forecasts of an arbitrary event ([ROUTE-MASS] ⇒ forest.md §2.1,
  §2.3 "charge each remaining ear to its prescribed forecast … The mass is `d^{-N}`").
* `fore_count`: at most `W + 1` counted successes per stopped path (forest.md §2.3 "There are at most
  `2Ah+1` counted successes on any realized walk").
* `fore_psi_moment`: the counted-success path functional `forePsi` has exponential moment `≤ 2e^c`
  under the bare law of every directed problem.
* `fore_charged_of_det`: the frozen conclusion of `fore_charged` from [ROUTE-MASS], [PREF-MAX] and the
  deterministic statement `ForeDetStmt` (both orientations, maximum over scales).

`ForeDetStmt` itself is proved by the round-2 node [FD-ASM] `fore_det` from the five frozen
sub-statements of `SCForestForeDefs.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## Definitions: failing extensions, counted successes, the path functional, the test -/

section defs

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- **Failing extensions** of a history with path `τ` (newest first; the conditions of
`EarTrajStmt`): a live list `σ` of `G[S]` from the root extending `τ`, and a vertex `z ∈ σ` adjacent
to the head of `σ` that is not its predecessor. The bare walk follows `σ` and then selects the slot
of `z`: it fails at move `|σ|` with repeat index `I = pivIdx σ z`. -/
noncomputable def foreFE (Q : DirectedProblem V d) (τ : List V) : Finset (List V × V) :=
  ((liveSet Q.GS Q.root) ×ˢ (univ : Finset V)).filter (fun σz => τ <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
    (∀ x, σz.1.head? = some x → Q.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)

/-- **Counted success** (forest.md §2.3: "Only count successful departures with no later successful
departure `j'` satisfying `D=(j'−j)/2>Ah`"): the test `T` holds at departure `s` for the stopped path
`σ` with repeat index `i`, and fails at every departure later than `s + W` (`W = 2Ah`). -/
def foreCounted (T : List V → ℕ → ℕ → Prop) (W : ℕ) (σ : List V) (i s : ℕ) : Prop :=
  T σ i s ∧ ∀ s', s + W < s' → ¬ T σ i s'

open Classical in
/-- **The counted-success path functional.** For a vertex list `π = [v_t, …, v_0]` (newest first) of
the problem `Q`: the sum over the departures `s ≤ t` and over the failing extensions `(σ, z)` of the
prefix `π.drop (t - s) = P_s` whose stopped path passes the counted test at `s`, of the trajectory
mass `d^{-(|σ| - s)}` (forest.md §2.3: "charge each remaining ear to its prescribed forecast … The
mass is `d^{-N}`"). The test may depend on the problem `Q` (orientation). -/
noncomputable def forePsi (T : DirectedProblem V d → List V → ℕ → ℕ → Prop) (W : ℕ)
    (Q : DirectedProblem V d) (π : List V) : ℝ :=
  ∑ s ∈ range π.length, ∑ σz ∈ foreFE Q (π.drop (π.length - 1 - s)),
    if foreCounted (T Q) W σz.1 (pivIdx σz.1 σz.2) s then ((d : ℝ)⁻¹) ^ (σz.1.length - s) else 0

/-- A nonbacktracking walk of `G`, as a vertex list (forest.md §2.1: "This gives a nonbacktracking
walk … The walk need not be simple"). -/
def NBChain (G : SimpleGraph V) (γ : List V) : Prop :=
  γ.IsChain G.Adj ∧ ∀ (k : ℕ) (a : V), γ[k]? = some a → γ[k + 2]? ≠ some a

/-- **(F6)** for the departure `s` with terminal index `i` (`ℓ = s - i`), segment length `N` and
alternate end index `k` (integer comparisons; `ε = 1/20`): `k - i ≤ (1/2 - ε)ℓ`, or
`k - i ≤ ℓ/2` and `ℓ > 100N`. -/
def foreF6 (N i s k : ℕ) : Prop :=
  20 * ((k : ℤ) - i) ≤ 9 * ((s : ℤ) - i) ∨
    (2 * ((k : ℤ) - i) ≤ (s : ℤ) - i ∧ 100 * (N : ℤ) < (s : ℤ) - i)

/-- **The success test (F6)** (forest.md §2.3: "Call a departure `j` successful if the following
conditions hold on the stopped walk. Its first failure `T>j` is a repeat of `v_i` with `i<j`. Write
`N=T−j` and `ℓ=j−i`. Require `N>2C_1h`. Somewhere within `C_0h+3` steps of the midpoint of this
attempted segment, at a vertex `w`, there must be a nonbacktracking walk of length at most
`N/2+C_0h` starting with an edge different from both segment edges there and ending at some `v_k`
with (F6). The existence test uses the original graph and all vertices before `j`."). Here `σ` is
the stopped path (newest first, chronological list `σ.reverse`, `T = |σ|`), `i` the repeat index
(the attempted vertex is `σ.reverse[i]`), `s` the departure, `G` the original graph `G[S]` and `Rm`
a set of removed vertices that also count as ends (for the reversed orientation, the removed start
`v_t` of `revProblem P (v_t, v_{t-1})`, which precedes every vertex of the reversed walk). -/
def foreTest (G : SimpleGraph V) (Rm : Finset V) (C₀ K₁ h : ℕ) (σ : List V) (i s : ℕ) : Prop :=
  i < s ∧ s < σ.length ∧ 2 * K₁ * h < σ.length - s ∧
  ∃ p : ℕ, s < p ∧ p < σ.length ∧ 2 * p ≤ s + σ.length + 2 * (C₀ * h + 3) ∧
    s + σ.length ≤ 2 * p + 2 * (C₀ * h + 3) ∧
    ∃ γ : List V, NBChain G γ ∧ 2 ≤ γ.length ∧ γ.head? = σ.reverse[p]? ∧
      2 * (γ.length - 1) ≤ (σ.length - s) + 2 * (C₀ * h) ∧
      γ[1]? ≠ σ.reverse[p - 1]? ∧ γ[1]? ≠ (σ.reverse ++ (σ.reverse[i]?).toList)[p + 1]? ∧
      ((∃ k, k < s ∧ γ.getLast? = σ.reverse[k]? ∧ foreF6 (σ.length - s) i s k) ∨
        ∃ v ∈ Rm, γ.getLast? = some v)

/-- The test family of [F-FORE]: the original graph is `P.GS` for both orientations; the removed
vertices of a problem `Q` are `P.S \ Q.S` (empty for `Q = P`, `{v_t}` for the reversed problem). -/
def foreT (P : DirectedProblem V d) (C₀ K₁ h : ℕ) :
    DirectedProblem V d → List V → ℕ → ℕ → Prop :=
  fun Q => foreTest P.GS (P.S \ Q.S) C₀ K₁ h

/-- The value of a functional `f` of the stopped path and the repeat index on a word whose bare walk
has failed at a repeat (`0` otherwise). -/
noncomputable def foreFailVal (Q : DirectedProblem V d) (f : List V → ℕ → ℝ) : Fn d := fun _ w =>
  match bareFail Q w with
  | some (_, some i) => f (bareLast Q w) i
  | _ => 0

/-- `foreFailVal` restricted to failures at move `T`. -/
noncomputable def foreFailAt (Q : DirectedProblem V d) (f : List V → ℕ → ℝ) (T : ℕ) : Fn d :=
  fun _ w =>
    match bareFail Q w with
    | some (T', some i) => if T' = T then f (bareLast Q w) i else 0
    | _ => 0

open Classical in
/-- The admissible failing vertices at a stopped path `σ`. -/
noncomputable def foreZs (Q : DirectedProblem V d) (σ : List V) : Finset V :=
  univ.filter (fun z => z ∈ σ ∧ (∀ x, σ.head? = some x → Q.GS.Adj x z) ∧ σ.tail.head? ≠ some z)

open Classical in
/-- The forecast rewards of counted success at departure `s` (read at the final horizon). -/
noncomputable def foreY (T : List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) :
    ℕ → Fn d :=
  fun s => foreFailVal Q (fun σ i => if foreCounted T W σ i s then 1 else 0)

end defs

/-! ## The bare walk after a failure, and the failing step -/

section bare

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (Q : DirectedProblem V d)

lemma fore_bareRun_ext_none {t : ℕ} (w : Word d t) (ℓ : Letter d) (h : Q.bareRun w = none) :
    Q.bareRun (ext w ℓ) = none := by
  rw [Q.bareRun_ext, h]; rfl

lemma fore_bareFail_ext_dead {t : ℕ} (w : Word d t) (ℓ : Letter d) (h : Q.bareRun w = none) :
    bareFail Q (ext w ℓ) = bareFail Q w := by
  simp only [bareFail, s1_ext_tail, h]
  cases bareFail Q w <;> rfl

lemma fore_bareLast_ext_of_dead {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (h : Q.bareRun (ext w ℓ) = none) : bareLast Q (ext w ℓ) = bareLast Q w := by
  simp only [bareLast, h, s1_ext_tail]

lemma fore_bareLast_ext_dead {t : ℕ} (w : Word d t) (ℓ : Letter d) (h : Q.bareRun w = none) :
    bareLast Q (ext w ℓ) = bareLast Q w :=
  fore_bareLast_ext_of_dead Q w ℓ (fore_bareRun_ext_none Q w ℓ h)

lemma fore_avgL_sum {ι : Type*} (s : Finset ι) (g : ι → Letter d → ℝ) :
    DeletionTree.avgL (fun ℓ => ∑ z ∈ s, g z ℓ) = ∑ z ∈ s, DeletionTree.avgL (g z) := by
  unfold DeletionTree.avgL
  rw [Finset.sum_comm, Finset.mul_sum]

lemma fore_bareLast_live {t : ℕ} (w : Word d t) (h : (Q.bareRun w).isSome = true) :
    bareLast Q w = barePath Q w := by
  cases t with
  | zero => rfl
  | succ t =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 h
    simp only [bareLast, hbs]

lemma fore_bareFail_live : ∀ {t : ℕ} (w : Word d t), (Q.bareRun w).isSome = true →
    bareFail Q w = none
  | 0, _, _ => rfl
  | t + 1, w, h => by
    have ht : (Q.bareRun (Fin.tail w)).isSome = true := barePath_wpre_tail_live Q w h
    have ih := fore_bareFail_live (Fin.tail w) ht
    obtain ⟨bs0, hb0⟩ := Option.isSome_iff_exists.1 ht
    have hstep : (Q.bareStep bs0 (w 0)).isSome = true := by
      have e : Q.bareRun w = (Q.bareRun (Fin.tail w)).bind (fun bs => Q.bareStep bs (w 0)) := rfl
      rw [e, hb0] at h; exact h
    obtain ⟨bs1, hb1⟩ := Option.isSome_iff_exists.1 hstep
    simp only [bareFail, ih, hb0, hb1]

/-- The arrival vertex of the bare state is the second vertex of the bare path. -/
lemma fore_pred_eq : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), Q.bareRun w = some bs →
    bs.pred = (barePath Q w).tail.head?
  | 0, w, bs, h => by
    have h' : (some ⟨{Q.root}, Q.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h'); rfl
  | t + 1, w, bs, h => by
    have h' : (Q.bareRun (Fin.tail w)).bind (fun bs => Q.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, -, -, -, hbs⟩ := Q.bdc_step hstep
    obtain ⟨-, -, hhead, -⟩ := bare_path_mass_spec Q (Fin.tail w) bs0 hb0
    have hp : barePath Q w = bs.cur :: barePath Q (Fin.tail w) := by simp only [barePath, h]
    rw [hp, hbs]
    simp only [List.tail_cons]
    exact hhead.symm

/-- **The failing step.** From a bare-live history whose current slot of `ℓ` holds a visited
vertex `z` of `S`, the walk fails at the next move with repeat index `pivIdx (barePath) z`. -/
lemma fore_fail_step {t : ℕ} (w : Word d t) (bs : BareState V) (hbs : Q.bareRun w = some bs)
    (ℓ : Letter d) (z : V) (hz : Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z) (hzS : z ∈ Q.S)
    (hzv : z ∈ bs.visited) :
    Q.bareRun (ext w ℓ) = none ∧
      bareFail Q (ext w ℓ) = some (t + 1, some (pivIdx (barePath Q w) z)) := by
  have hstep : Q.bareStep bs ℓ = none := by
    unfold DirectedProblem.bareStep; rw [hz]; simp [hzv]
  have hrun : Q.bareRun (ext w ℓ) = none := by rw [Q.bareRun_ext, hbs]; exact hstep
  refine ⟨hrun, ?_⟩
  have hf := fore_bareFail_live Q w (by rw [hbs]; rfl)
  have h0 : (ext w ℓ) 0 = ℓ := Fin.cons_zero _ _
  simp only [bareFail, s1_ext_tail, hf, hbs, h0, hstep, repIdx, hz, hzS, hzv, and_self, if_true,
    pivIdx]

lemma fore_failAt_nonneg (f : List V → ℕ → ℝ) (hf : ∀ σ i, 0 ≤ f σ i) (T : ℕ) :
    ∀ t (w : Word d t), 0 ≤ foreFailAt Q f T t w := by
  intro t w
  unfold foreFailAt
  rcases bareFail Q w with _ | ⟨T', _ | i⟩
  · exact le_rfl
  · exact le_rfl
  · dsimp only; split_ifs
    · exact hf _ _
    · exact le_rfl

lemma fore_failVal_nonneg (f : List V → ℕ → ℝ) (hf : ∀ σ i, 0 ≤ f σ i) :
    ∀ t (w : Word d t), 0 ≤ foreFailVal Q f t w := by
  intro t w
  unfold foreFailVal
  rcases bareFail Q w with _ | ⟨T', _ | i⟩
  · exact le_rfl
  · exact le_rfl
  · exact hf _ _

/-- After a failure the failure functional is frozen. -/
lemma fore_condE_dead (hd : 2 ≤ d) (f : List V → ℕ → ℝ) (T : ℕ) :
    ∀ (k t : ℕ) (w : Word d t), Q.bareRun w = none →
      condE (foreFailAt Q f T) k t w = foreFailAt Q f T t w
  | 0, t, w, _ => rfl
  | k + 1, t, w, h => by
    simp only [condE]
    have : ∀ ℓ, condE (foreFailAt Q f T) k (t + 1) (ext w ℓ) = foreFailAt Q f T t w := by
      intro ℓ
      rw [fore_condE_dead hd f T k (t + 1) (ext w ℓ) (fore_bareRun_ext_none Q w ℓ h)]
      simp only [foreFailAt, fore_bareFail_ext_dead Q w ℓ h, fore_bareLast_ext_dead Q w ℓ h]
    simp only [this]
    exact DeletionTree.am_avgL_const hd _

/-- **One prescribed failing step.** From a bare-live history at time `t` with path `σ`, the
forecast of the failure functional at move `t + 1` is at least `1/d` times the sum over the
admissible failing vertices `z`. -/
lemma fore_inner (hd : 2 ≤ d) (f : List V → ℕ → ℝ) (hf : ∀ σ i, 0 ≤ f σ i) {t : ℕ}
    (w : Word d t) (hw : (Q.bareRun w).isSome = true) (k : ℕ) :
    (d : ℝ)⁻¹ * ∑ z ∈ foreZs Q (barePath Q w), f (barePath Q w) (pivIdx (barePath Q w) z) ≤
      condE (foreFailAt Q f (t + 1)) (k + 1) t w := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨-, -, hhead, hvis, hroot, hpred⟩ := bare_path_mass_spec Q w bs hbs
  have hpe := fore_pred_eq Q w bs hbs
  set σ := barePath Q w with hσ
  have hmemZ : ∀ z ∈ foreZs Q σ, z ∈ σ ∧ Q.GS.Adj bs.cur z ∧ bs.pred ≠ some z := by
    intro z hz
    simp only [foreZs, mem_filter, mem_univ, true_and] at hz
    obtain ⟨hzσ, hadj, hnp⟩ := hz
    exact ⟨hzσ, hadj bs.cur hhead, by rw [hpe]; exact hnp⟩
  have hslot : ∀ z ∈ foreZs Q σ, ∃ j, Q.slots bs.cur bs.pred j = some z := by
    intro z hz
    obtain ⟨-, ha, hnp⟩ := hmemZ z hz
    exact Q.slot_cover bs.cur bs.pred z ha.2.2 ha.1 hnp hroot (fun x hx => (hpred x hx).1)
  -- the value on a letter selecting an admissible `z`
  have hval : ∀ ℓ : Letter d, ∀ z ∈ foreZs Q σ, Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z →
      condE (foreFailAt Q f (t + 1)) k (t + 1) (ext w ℓ) = f σ (pivIdx σ z) := by
    intro ℓ z hz hsz
    obtain ⟨hzσ, ha, -⟩ := hmemZ z hz
    obtain ⟨hrun, hfail⟩ := fore_fail_step Q w bs hbs ℓ z hsz ha.2.2 ((hvis z).2 hzσ)
    rw [fore_condE_dead Q hd f (t + 1) k (t + 1) (ext w ℓ) hrun]
    simp only [foreFailAt, hfail, if_true, fore_bareLast_ext_of_dead Q w ℓ hrun,
      fore_bareLast_live Q w hw]
    rfl
  -- the pointwise lower bound
  have hpt : ∀ ℓ : Letter d, (∑ z ∈ foreZs Q σ,
      (if Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then f σ (pivIdx σ z) else 0)) ≤
      condE (foreFailAt Q f (t + 1)) k (t + 1) (ext w ℓ) := by
    intro ℓ
    have hnn : 0 ≤ condE (foreFailAt Q f (t + 1)) k (t + 1) (ext w ℓ) :=
      DirectedProblem.en_condE_nonneg (fore_failAt_nonneg Q f hf (t + 1)) _ _ _
    by_cases hex : ∃ z ∈ foreZs Q σ, Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z
    · obtain ⟨z₀, hz₀, hs₀⟩ := hex
      rw [Finset.sum_eq_single_of_mem z₀ hz₀ (fun z _ hne => by
        rw [if_neg]; intro hs; rw [hs₀] at hs; exact hne (Option.some.inj hs).symm), if_pos hs₀,
        hval ℓ z₀ hz₀ hs₀]
    · push Not at hex
      rw [Finset.sum_eq_zero (fun z hz => if_neg (hex z hz))]
      exact hnn
  -- averaging
  have havg : ∀ z ∈ foreZs Q σ, DeletionTree.avgL (fun ℓ : Letter d =>
      if Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) = (d : ℝ)⁻¹ := by
    intro z hz
    obtain ⟨j, hj⟩ := hslot z hz
    have e : (fun ℓ : Letter d => if Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) =
        fun ℓ => if ℓ.1 ℓ.2 = j then 1 else 0 := by
      funext ℓ
      by_cases hl : ℓ.1 ℓ.2 = j
      · rw [if_pos hl, if_pos (by rw [hl]; exact hj)]
      · rw [if_neg hl, if_neg (fun hs => hl (Q.slot_inj _ _ _ _ _ hs hj))]
    rw [e, DirectedProblem.avgL_slot_ind hd j, one_div]
  calc (d : ℝ)⁻¹ * ∑ z ∈ foreZs Q σ, f σ (pivIdx σ z)
      = ∑ z ∈ foreZs Q σ, f σ (pivIdx σ z) * DeletionTree.avgL (fun ℓ : Letter d =>
          if Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z hz => by rw [havg z hz]; ring
    _ = DeletionTree.avgL (fun ℓ : Letter d => ∑ z ∈ foreZs Q σ,
          (if Q.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some z then f σ (pivIdx σ z) else 0)) := by
        rw [fore_avgL_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← DeletionTree.am_avgL_smul]
        congr 1; funext ℓ
        split_ifs <;> ring
    _ ≤ DeletionTree.avgL (fun ℓ => condE (foreFailAt Q f (t + 1)) k (t + 1) (ext w ℓ)) :=
        DeletionTree.am_avgL_mono hpt
    _ = condE (foreFailAt Q f (t + 1)) (k + 1) t w := rfl

end bare

/-! ## The prescribed-trajectory forecast (any event) -/

section traj

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The tower property of `condE`. -/
lemma fore_condE_tower (F : Fn d) (k : ℕ) : ∀ (m t : ℕ) (w : Word d t),
    condE F (m + k) t w = condE (fun t' w' => condE F k t' w') m t w
  | 0, t, w => by
    show condE F (0 + k) t w = condE F k t w
    rw [Nat.zero_add]
  | m + 1, t, w => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [condE]
    congr 1; funext ℓ
    exact fore_condE_tower F k m (t + 1) (ext w ℓ)

/-- [ROUTE-MASS] and one failing step, at a fixed number `m + 1` of moves. -/
lemma fore_traj_m (Q : DirectedProblem V d) (hd : 2 ≤ d) (HR : RouteMassStmt d)
    (f : List V → ℕ → ℝ) (hf : ∀ σ i, 0 ≤ f σ i) {s : ℕ} (u : Word d s)
    (hu : (Q.bareRun u).isSome = true) (m r : ℕ) :
    ∑ σ ∈ (liveSet Q.GS Q.root).filter (fun σ => σ.length = s + m + 1 ∧ barePath Q u <:+ σ),
        ((d : ℝ)⁻¹) ^ m * ((d : ℝ)⁻¹ * ∑ z ∈ foreZs Q σ, f σ (pivIdx σ z)) ≤
      condE (foreFailAt Q f (s + m + 1)) (m + (r + 1)) s u := by
  rw [fore_condE_tower, ← HR Q (fun σ => (d : ℝ)⁻¹ * ∑ z ∈ foreZs Q σ, f σ (pivIdx σ z)) m u hu]
  refine s1_condE_mono_at m s u (fun t' ht' w' => ?_)
  by_cases hw' : (Q.bareRun w').isSome = true
  · rw [if_pos hw']
    subst ht'
    exact fore_inner Q hd f hf w' hw' r
  · rw [if_neg hw']
    exact DirectedProblem.en_condE_nonneg (fore_failAt_nonneg Q f hf (s + m + 1)) _ _ _

/-- **[F-FORE] prescribed trajectories** (forest.md §2.1 "Given `j`, the ear specifies one
attempted trajectory of mass `d^{-N}`, first failing on the terminal pivot"; §2.3 "charge each
remaining ear to its prescribed forecast … The mass is `d^{-N}`"). From a bare-live history `u` at
time `s`, the trajectory masses of all failing extensions, weighted by a nonnegative functional
`f(σ, I)` of the stopped path and the repeat index, add up to at most the forecast of
`f(P_T, I)` at any final horizon `nf > |V|`. -/
theorem fore_traj (Q : DirectedProblem V d) (hd : 2 ≤ d) (HR : RouteMassStmt d)
    (f : List V → ℕ → ℝ) (hf : ∀ σ i, 0 ≤ f σ i) {s : ℕ} (u : Word d s)
    (hu : (Q.bareRun u).isSome = true) (nf : ℕ) (hnf : Fintype.card V < nf) :
    ∑ σz ∈ foreFE Q (barePath Q u), ((d : ℝ)⁻¹) ^ (σz.1.length - s) * f σz.1 (pivIdx σz.1 σz.2) ≤
      condE (foreFailVal Q f) (nf - s) s u := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨-, hlen, -⟩ := bare_path_mass_spec Q u bs hbs
  set τ := barePath Q u with hτ
  -- lengths of extensions
  have hlenσ : ∀ σ ∈ liveSet Q.GS Q.root, τ <:+ σ → s + 1 ≤ σ.length ∧ σ.length < nf := by
    intro σ hσ hsuf
    have h1 := hsuf.length_le
    have h2 := ((mem_liveSet Q.GS).1 hσ).2.1.length_le_card
    omega
  -- step 1: rewrite the left side as a sum over `m`
  set G : List V → ℝ := fun σ => ∑ z ∈ foreZs Q σ,
    ((d : ℝ)⁻¹) ^ (σ.length - s) * f σ (pivIdx σ z) with hG
  have hL1 : ∑ σz ∈ foreFE Q τ, ((d : ℝ)⁻¹) ^ (σz.1.length - s) * f σz.1 (pivIdx σz.1 σz.2) =
      ∑ σ ∈ (liveSet Q.GS Q.root).filter (fun σ => τ <:+ σ), G σ := by
    rw [foreFE, Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hs : τ <:+ σ
    · rw [if_pos hs, hG]
      simp only [foreZs]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hc : z ∈ σ ∧ (∀ x, σ.head? = some x → Q.GS.Adj x z) ∧ σ.tail.head? ≠ some z
      · rw [if_pos ⟨hs, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]
    · rw [if_neg hs]
      exact Finset.sum_eq_zero fun z _ => if_neg (fun h => hs h.1)
  have hL2 : ∑ σ ∈ (liveSet Q.GS Q.root).filter (fun σ => τ <:+ σ), G σ =
      ∑ m ∈ range (nf - s - 1), ∑ σ ∈ (liveSet Q.GS Q.root).filter
        (fun σ => σ.length = s + m + 1 ∧ τ <:+ σ), G σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ.length - s - 1)
      (t := range (nf - s - 1)) (fun σ hσ => by
        rw [Finset.mem_filter] at hσ
        have := hlenσ σ hσ.1 hσ.2
        rw [Finset.mem_range]; omega)]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := hlenσ σ h1 h2
      exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, by omega⟩
  -- step 2: the right side dominates the sum over `m` of the fixed-move parts
  have hR : ∑ m ∈ range (nf - s - 1), condE (foreFailAt Q f (s + m + 1)) (nf - s) s u ≤
      condE (foreFailVal Q f) (nf - s) s u := by
    rw [← s1_condE_sum]
    refine s1_condE_mono_at _ _ _ (fun t' _ w' => ?_)
    unfold foreFailAt foreFailVal
    rcases bareFail Q w' with _ | ⟨T', _ | i⟩
    · simp
    · simp
    · dsimp only
      by_cases hm : ∃ m ∈ range (nf - s - 1), T' = s + m + 1
      · obtain ⟨m₀, hm₀, he⟩ := hm
        rw [Finset.sum_eq_single_of_mem m₀ hm₀ (fun m _ hne => if_neg (by omega)), if_pos he]
      · push Not at hm
        rw [Finset.sum_eq_zero (fun m hmr => if_neg (hm m hmr))]
        exact hf _ _
  -- step 3: each `m`
  have hm : ∀ m ∈ range (nf - s - 1), ∑ σ ∈ (liveSet Q.GS Q.root).filter
      (fun σ => σ.length = s + m + 1 ∧ τ <:+ σ), G σ ≤
        condE (foreFailAt Q f (s + m + 1)) (nf - s) s u := by
    intro m hmr
    rw [Finset.mem_range] at hmr
    have e : nf - s = m + ((nf - s - m - 1) + 1) := by omega
    rw [e]
    refine le_trans (le_of_eq ?_) (fore_traj_m Q hd HR f hf u hu m (nf - s - m - 1))
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mem_filter] at hσ
    simp only [hG]
    rw [hσ.2.1, show s + m + 1 - s = m + 1 by omega, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hL1, hL2]
  exact le_trans (Finset.sum_le_sum hm) hR

end traj

/-! ## Counted successes: at most `W + 1` per stopped path; the exponential moment -/

section moment

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- **At most `2Ah+1` counted successes** (forest.md §2.3: "There are at most `2Ah+1` counted
successes on any realized walk"): two counted departures of one stopped path are at most `W`
apart. -/
lemma fore_count (T : List V → ℕ → ℕ → Prop) (W : ℕ) (σ : List V) (i nf : ℕ) :
    ((range nf).filter (fun s => foreCounted T W σ i s)).card ≤ W + 1 := by
  set S := (range nf).filter (fun s => foreCounted T W σ i s) with hS
  by_cases hne : S.Nonempty
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + W) := by
      intro s hs
      rw [Finset.mem_Icc]
      refine ⟨S.min'_le s hs, ?_⟩
      by_contra hlt
      push Not at hlt
      have h0 := (Finset.mem_filter.1 (S.min'_mem hne)).2
      have h1 := (Finset.mem_filter.1 hs).2
      exact h0.2 s hlt h1.1
    calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + W)).card := Finset.card_le_card hsub
      _ = W + 1 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

lemma fore_Y_nonneg (T : List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) :
    ∀ s t (w : Word d t), 0 ≤ foreY T W Q s t w := by
  intro s t w
  exact fore_failVal_nonneg Q _ (fun σ i => by split_ifs <;> norm_num) t w

lemma fore_Y_le_one (T : List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) :
    ∀ s t (w : Word d t), foreY T W Q s t w ≤ 1 := by
  intro s t w
  unfold foreY foreFailVal
  rcases bareFail Q w with _ | ⟨T', _ | i⟩
  · norm_num
  · norm_num
  · dsimp only; split_ifs <;> norm_num

open Classical in
lemma fore_Y_sum_le (T : List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) (nf : ℕ)
    (w : Word d nf) : ∑ s ∈ range nf, foreY T W Q s nf w ≤ (W : ℝ) + 1 := by
  unfold foreY foreFailVal
  rcases bareFail Q w with _ | ⟨T', _ | i⟩
  · simp only [Finset.sum_const_zero]; positivity
  · simp only [Finset.sum_const_zero]; positivity
  · dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast fore_count T W (bareLast Q w) i nf

lemma fore_wpre_last {t : ℕ} (w : Word d (t + 1)) (h : t ≤ t + 1) : wpre w t h = Fin.tail w := by
  funext i
  simp only [wpre, Fin.tail]
  congr 1
  apply Fin.ext
  simp

open Classical in
/-- `cumSum` as a sum over the strict prefixes. -/
lemma fore_cumSum_eq (live : LiveP d) (a : Fn d) :
    ∀ (t : ℕ) (w : Word d t), cumSum live a t w =
      ∑ s ∈ range t, preVal (fun s' w' => if live s' w' then a s' w' else 0) w s
  | 0, w => by simp [cumSum]
  | t + 1, w => by
    rw [Finset.sum_range_succ]
    have ih := fore_cumSum_eq live a t (Fin.tail w)
    have e1 : ∀ s ∈ range t, preVal (fun s' w' => if live s' w' then a s' w' else 0) w s =
        preVal (fun s' w' => if live s' w' then a s' w' else 0) (Fin.tail w) s := by
      intro s hs
      rw [Finset.mem_range] at hs
      simp only [preVal, dif_pos (show s ≤ t + 1 by omega), dif_pos (show s ≤ t by omega),
        barePath_wpre_tail w s (by omega) (by omega)]
    have e2 : preVal (fun s' w' => if live s' w' then a s' w' else 0) w t =
        if live t (Fin.tail w) then a t (Fin.tail w) else 0 := by
      simp only [preVal, dif_pos (show t ≤ t + 1 by omega), fore_wpre_last w]
    rw [Finset.sum_congr rfl e1, e2, ← ih]
    simp only [cumSum]

/-- Prefixes of bare-live words are bare-live. -/
lemma fore_wpre_live (Q : DirectedProblem V d) : ∀ (t : ℕ) (w : Word d t) (s : ℕ) (hs : s ≤ t),
    (Q.bareRun w).isSome = true → (Q.bareRun (wpre w s hs)).isSome = true
  | 0, w, s, hs, hw => by
    obtain rfl : s = 0 := by omega
    rw [barePath_wpre_self]; exact hw
  | t + 1, w, s, hs, hw => by
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · rw [barePath_wpre_tail w s hs (by omega)]
      exact fore_wpre_live Q t (Fin.tail w) s (by omega) (barePath_wpre_tail_live Q w hw)
    · obtain rfl : s = t + 1 := by omega
      rw [barePath_wpre_self]; exact hw

lemma fore_psi_nonneg (T : DirectedProblem V d → List V → ℕ → ℕ → Prop) (W : ℕ)
    (Q : DirectedProblem V d) (π : List V) : 0 ≤ forePsi T W Q π := by
  unfold forePsi
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun σz _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- **The path functional is dominated by the forecast sum.** On a bare-live word of `Q`,
`forePsi` is at most `1 +` the cumulative forecast of counted success. -/
lemma fore_psi_le (hd : 2 ≤ d) (HR : RouteMassStmt d)
    (T : DirectedProblem V d → List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (hw : (Q.bareRun w).isSome = true) :
    forePsi T W Q (barePath Q w) ≤
      1 + cumSum Q.bareLiveP (fcast (Fintype.card V + 1) (foreY (T Q) W Q)) t w := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlv, hlen, -⟩ := bare_path_mass_spec Q w bs hbs
  have htV : t + 1 ≤ Fintype.card V := hlen ▸ hlv.2.1.length_le_card
  set nf := Fintype.card V + 1 with hnf
  set a : Fn d := fcast nf (foreY (T Q) W Q) with ha
  have hterm : ∀ s ∈ range (t + 1), (∑ σz ∈ foreFE Q ((barePath Q w).drop
      (t + 1 - 1 - s)), if foreCounted (T Q) W σz.1 (pivIdx σz.1 σz.2) s then
        ((d : ℝ)⁻¹) ^ (σz.1.length - s) else 0) ≤ preVal a w s := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [preVal, dif_pos (show s ≤ t by omega)]
    have hsl : t + 1 - 1 - s = t - s := by omega
    have hp := barePath_wpre Q w hw s (by omega)
    rw [hsl, ← hp]
    have hlive := fore_wpre_live Q t w s (by omega) hw
    have hT := fore_traj Q hd HR (fun σ i => if foreCounted (T Q) W σ i s then 1 else 0)
      (fun σ i => by split_ifs <;> norm_num) (wpre w s (by omega)) hlive nf (by omega)
    have hs' : s < nf := by omega
    simp only [ha, fcast, if_pos hs', foreY]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun σz _ => ?_)) hT
    split_ifs <;> ring
  unfold forePsi
  rw [hlen]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_range_succ]
  have hlast : preVal a w t ≤ 1 := by
    rw [preVal, dif_pos le_rfl, barePath_wpre_self]
    simp only [ha, fcast]
    split_ifs
    · have := s1_condE_mono (F := foreY (T Q) W Q t) (G := fun _ _ => (1 : ℝ)) 0
        (fun t' _ w' => fore_Y_le_one (T Q) W Q t t' w') (nf - t) t w (Nat.zero_le _)
      rwa [s1_condE_const hd] at this
    · norm_num
  have hcum : ∑ s ∈ range t, preVal a w s = cumSum Q.bareLiveP a t w := by
    rw [fore_cumSum_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    simp only [preVal, dif_pos (show s ≤ t by omega)]
    have hl : Q.bareLiveP s (wpre w s (by omega)) := fore_wpre_live Q t w s (by omega) hw
    rw [if_pos hl]
  linarith

/-- **Counted forecasts have an exponential moment under every problem** (forest.md §2.3: "the sum
of the conditional probabilities of counted success at each departure, given its history, is at most
`ChZ` by the same restart argument as in §2.1"; §1: "These bounds also work for the probabilities of
selected events with a common uniform bound on the number of successes on one trajectory"). For any
success test `T` and window `W`, and every directed problem `Q` and horizon `t`, the counted-success
path functional has exponential moment at most `2e^{c}` at rate `c = 1/(2(W+1))`. -/
theorem fore_psi_moment (hd : 2 ≤ d) (HR : RouteMassStmt d)
    (T : DirectedProblem V d → List V → ℕ → ℕ → Prop) (W : ℕ) (Q : DirectedProblem V d) (t : ℕ) :
    ∑ w : Word d t, (if (Q.bareRun w).isSome then
      mass d t * Real.exp (1 / (2 * ((W : ℝ) + 1)) * forePsi T W Q (barePath Q w)) else 0) ≤
      2 * Real.exp (1 / (2 * ((W : ℝ) + 1))) := by
  set c : ℝ := 1 / (2 * ((W : ℝ) + 1)) with hc
  set nf := Fintype.card V + 1
  set a : Fn d := fcast nf (foreY (T Q) W Q) with ha
  have hW : (0 : ℝ) < (W : ℝ) + 1 := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hcM : c * ((W : ℝ) + 1) = 1 / 2 := by rw [hc]; field_simp
  have ha0 : ∀ t w, 0 ≤ a t w := fun t w => fcast_nonneg nf _ (fore_Y_nonneg (T Q) W Q) t w
  have hUR : UnifRem Q.bareLiveP a ((W : ℝ) + 1) :=
    fcast_unifRem hd Q.bareLiveP nf _ (fore_Y_nonneg (T Q) W Q) hW.le (fore_Y_sum_le (T Q) W Q nf)
  have hom := ordered_moments Q.bareLiveP Q.bareLive_closed a ha0 hUR hc0
    (by rw [hcM]; norm_num) t
  rw [hcM] at hom
  unfold nomE at hom
  have hm : ∀ w : Word d t, 0 ≤ mass d t := fun _ => by unfold mass; positivity
  calc ∑ w : Word d t, (if (Q.bareRun w).isSome then
        mass d t * Real.exp (c * forePsi T W Q (barePath Q w)) else 0)
      ≤ ∑ w : Word d t, mass d t * Real.exp (c * (1 + cumSum Q.bareLiveP a t w)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hm w)
          exact mul_le_mul_of_nonneg_left (fore_psi_le hd HR T W Q w hw) hc0
        · exact mul_nonneg (hm w) (Real.exp_pos _).le
    _ = Real.exp c * ∑ w : Word d t, mass d t * Real.exp (c * cumSum Q.bareLiveP a t w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_add, mul_one, Real.exp_add]; ring
    _ ≤ Real.exp c * (1 / (1 - 1 / 2)) := mul_le_mul_of_nonneg_left hom (Real.exp_pos _).le
    _ = 2 * Real.exp c := by norm_num; ring

end moment

/-! ## Generic helpers for the assembly -/

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The exponential of a finite maximum is at most the sum of the exponentials (forest.md line 3:
"We may maximize over polynomially many such charges by summing their exponential moments"). -/
lemma fore_exp_sup_le {N : ℕ} (H : Finset ℕ) (hH : H.Nonempty) (g : ℕ → Word d N → ℝ) :
    ∑ w : Word d N, mass d N * Real.exp (H.sup' hH (fun h => g h w)) ≤
      ∑ h ∈ H, ∑ w : Word d N, mass d N * Real.exp (g h w) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨h₀, hh₀, he⟩ := Finset.exists_mem_eq_sup' hH (fun h => g h w)
  rw [he, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold mass; positivity)
  exact Finset.single_le_sum (f := fun h => Real.exp (g h w)) (fun h _ => (Real.exp_pos _).le) hh₀

/-- A running maximum at a prefix is at most the running maximum at the horizon. -/
lemma fore_liveMax_wpre (live : LiveP d) (F : Fn d) : ∀ (N : ℕ) (w : Word d N) (t : ℕ)
    (ht : t ≤ N), liveMax live F t (wpre w t ht) ≤ liveMax live F N w
  | 0, w, t, ht => by
    obtain rfl : t = 0 := by omega
    rw [barePath_wpre_self]
  | N + 1, w, t, ht => by
    rcases Nat.lt_or_ge t (N + 1) with h | h
    · rw [barePath_wpre_tail w t ht (by omega)]
      exact le_trans (fore_liveMax_wpre live F N (Fin.tail w) t (by omega))
        (sm_liveMax_mono live F N w)
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self]

/-- `exp((x+y)/2) ≤ (e^x + e^y)/2`. -/
lemma fore_exp_half_add (x y : ℝ) :
    Real.exp ((x + y) / 2) ≤ (Real.exp x + Real.exp y) / 2 := by
  have e : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have a1 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have a2 : Real.exp y = Real.exp (y / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [e, a1, a2]
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]

lemma fore_support_subset {H : SimpleGraph V} (S : Finset V)
    (hH : ∀ x y, H.Adj x y → x ∈ S ∧ y ∈ S) :
    ∀ {u v : V} (p : H.Walk u v), u ∈ S → ∀ z ∈ p.support, z ∈ S
  | _, _, .nil, hu, z, hz => by
    rw [Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hu
  | _, _, .cons h q, hu, z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact fore_support_subset S hH q (hH _ _ h).2 z hz

/-- Depths of rooted vertices of `S` are `< |S|`. -/
lemma fore_depth_lt (P : DirectedProblem V d) (l : List V) {x : V} (hxS : x ∈ P.S)
    (hx : Rooted (exH P l) (exX P l) x) : depth (exH P l) (exX P l) x < P.S.card := by
  classical
  obtain ⟨i, hi, hr⟩ := hx
  have hp : hr.some.bypass.IsPath := Walk.bypass_isPath _
  have h1 : depth (exH P l) (exX P l) x ≤ hr.some.bypass.length :=
    Nat.sInf_le ⟨i, hi, hr.some.bypass, rfl⟩
  have hsub : hr.some.bypass.support.toFinset ⊆ P.S := fun z hz =>
    fore_support_subset (H := exH P l) P.S (fun a b h => ⟨h.1.2.1, h.1.2.2⟩) _ hxS z
      (List.mem_toFinset.1 hz)
  have h2 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at h2
  omega

/-- Chord depths are `< |S|`. -/
lemma fore_edgeDepth_lt (P : DirectedProblem V d) (l : List V) (par : V → Option V) {e : Sym2 V}
    (he : e ∈ chords (exH P l) (exX P l) par) : edgeDepth (exH P l) (exX P l) e < P.S.card := by
  classical
  obtain ⟨hE, hR, -⟩ := (Finset.mem_filter.1 he).2
  revert hE hR
  refine Sym2.ind (fun x y => ?_) e
  intro hE hR
  have hxy : (exH P l).Adj x y := hE
  have := fore_depth_lt P l hxy.1.2.1 (hR x (Sym2.mem_mk_left x y))
  simp only [edgeDepth, Sym2.lift_mk]
  exact lt_of_le_of_lt (min_le_left _ _) this

/-- Scales `h ≥ |S|` carry no remaining forecasts (`1 ≤ K₁`). -/
lemma fore_foreW_zero (P : DirectedProblem V d) (l : List V) (par : V → Option V) (asg : V → V)
    (C₂ : ℝ) {K₁ h : ℕ} (hK₁ : 1 ≤ K₁) (hh : P.S.card ≤ h) :
    foreW (exH P l) (exX P l) P.GS d l par asg C₂ K₁ h = 0 := by
  classical
  unfold foreW
  refine Finset.sum_eq_zero fun e he => ?_
  exfalso
  rw [Finset.mem_filter] at he
  have h1 := fore_edgeDepth_lt P l par he.1
  have h2 := he.2.2.2.1
  have : h ≤ K₁ * h := Nat.le_mul_of_pos_left h hK₁
  omega

lemma fore_remW_nonneg (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (ε : ℝ)
    (A h : ℕ) : 0 ≤ remW H X d par ε A h :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (crowdW_nonneg H X d par _)

lemma fore_revPsi_nonneg (P : DirectedProblem V d) (Ψ : DirectedProblem V d → List V → ℝ)
    (hΨ : ∀ Q π, 0 ≤ Ψ Q π) (l : List V) : 0 ≤ revPsi P Ψ l := by
  match l with
  | [] => exact le_rfl
  | [_] => exact le_rfl
  | v :: u :: rest =>
    simp only [revPsi]
    split_ifs
    · exact hΨ _ _
    · exact le_rfl

end helpers

/-! ## The deterministic half, and the reduction of [F-FORE] to it -/

/-- **[F-FORE-DET] The deterministic half of forest.md §2.3** (open; sub-lemmas FD-1 … FD-7 in the
design report). Constants first (`C₀` the witness constant of §2.1 ¶2, `K₁ = C₁`, `C₂ = C₀ + O(1)`
the (F4) test constant, `ε`, `C'`, `C₃ = d⁴`, `C₄` the trees at the last pivot, `A₀` with
`CORRECTIONS.md` R-P11), then every `A ≥ A₀`, every directed problem `P`, every live list `l` of
`G[S]` from the root (the prefix `P_t`), every exterior forest and assignment, and every `h ≥ 1`:
`foreW ≤ C₃ (Ψ_fwd + Ψ_rev) + C₄ + C'·remW`, where `Ψ_fwd = forePsi (foreT P C₀ K₁ h) (2Ah) P l`
is the total prescribed-trajectory mass of the counted successes along the prefixes of `l` in the
forward orientation, and `Ψ_rev = revPsi P (forePsi …) l` the same for the reversed walk
`revProblem P (v_t, v_{t-1})` along `[v_0, …, v_{t-1}]`.

Source content (forest.md §2.1 ¶2, §2.3; every step is deterministic):
* "Fix a chord counted in `W_h` and choose another one `f` at minimum distance among the other
  chords. A shortest connector from `e` to `f` uses only forest edges … Let `w` be the closest common
  ancestor … It lies on the ear within `h+1` of its middle edge. From `w`, follow the tree to `y`,
  take `f`, then follow the tree and assignment to a pivot `v_k`. This gives a nonbacktracking walk
  of length at most `N/2+C_0h` whose first edge is different from both edges of the ear at `w`";
* (F2) and the exclusion of (F3) (`¬ MidTest`): "It satisfies the success test by (F2) and the
  exclusion of (F3). The mass is `d^{-N}` and the multiplicity is bounded as in §2.1. This pays for
  those ears whose success is counted" (the `C₃ (Ψ_fwd + Ψ_rev)` term; `d^{-2r_e} ≤ d⁴ d^{-N}`);
* "Consider any unpaid ear, with later success `j'` on this prescribed continuation … (F7) … Thus
  the total unpaid cost is bounded by `Σ_{D>Ah} Σ_{0≤a≤(1/2−ε)D+O(h)} C d^{-D+2a+O(h)} W_{⌈3D⌉} ≤
  Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}`" (the `C'·remW` term, with `C'` independent of `A`);
* the reversed orientation loses exactly the ears ending at the last pivot `v_t` (the removed start
  of `revProblem P (v_t, v_{t-1})`); the chords meeting a tree assigned to `v_t` have total weight at
  most a constant (`≤ d+1` such roots, `≤ d^r` vertices at depth `r`, forest.md §1 "counting at most
  `C d^r` descendants at depth `r`"): the `C₄` term.

It is a closed proposition on concrete objects (fixed definitions, no free functions), constants
first, and it mentions no charge and no probability: it is to be proved (round 2), never assumed. -/
def ForeDetStmt (d : ℕ) : Prop :=
  ∃ (C₀ K₁ : ℕ) (C₂ ε C' C₃ C₄ : ℝ) (A₀ : ℕ), 1 ≤ K₁ ∧ 0 ≤ C₂ ∧ 0 < ε ∧ 0 ≤ C' ∧ 0 ≤ C₃ ∧
    0 ≤ C₄ ∧ ∀ A : ℕ, A₀ ≤ A → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (l : List V), IsLive P.GS P.root l → ∀ a : ExtData V,
      extAdm d V P l a → ∀ h : ℕ, 1 ≤ h →
        foreW (exH P l) (exX P l) P.GS d l a.1 a.2 C₂ K₁ h ≤
          C₃ * (forePsi (foreT P C₀ K₁ h) (2 * A * h) P l +
            revPsi P (forePsi (foreT P C₀ K₁ h) (2 * A * h)) l) + C₄ +
          C' * remW (exH P l) (exX P l) d a.1 ε A h

/-- **[F-FORE] from its deterministic half** (the frozen conclusion of `fore_charged`). The charge is
`Z = 1 + max_{1 ≤ h ≤ n} (c_h/2)(M^fwd_h + M^rev_h)` with `c_h = 1/(2(2Ah+1))` and `M_h` the running
maxima over bare-live prefixes of the forward and reversed counted-success functionals (forest.md
§2.1 "For all integer `h ≤ n` take the maximum of the normalized costs, incurring only a polynomial
factor in the exponential moment. Larger `h` give no new edges"; §1 "Sum the exponential estimates
over lengths `t ≤ n` and the `O_d(n)` reversed starts"). -/
theorem fore_charged_of_det {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_pref_max : PrefMaxStmt d) (H_det : ForeDetStmt d) :
    ∃ (C₂ : ℝ) (K₁ : ℕ) (ε C' : ℝ) (A₀ : ℕ),
    0 ≤ C₂ ∧ 0 < ε ∧ 0 ≤ C' ∧ ∀ A : ℕ, A₀ ≤ A →
      Charged d (extAdm d) (fun h => (h : ℝ) + 1) (foreRemQ d C₂ K₁ C' ε A) := by
  obtain ⟨C₀, K₁, C₂, ε, C', C₃, C₄, A₀, hK₁, hC₂, hε, hC', hC₃, hC₄, HD⟩ := H_det
  refine ⟨C₂, K₁, ε, C', A₀, hC₂, hε, hC', fun A hA => ?_⟩
  set e1 : ℝ := Real.exp 1 with he1
  have he10 : 0 < e1 := Real.exp_pos 1
  set B : ℝ := e1 * (1 + 2 * e1 * ((d : ℝ) + 2)) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1, 3 + (⌈B⌉₊ : ℝ), 4 * C₃ * (2 * A + 1) + C₄, one_pos, by positivity, ?_⟩
  intro V _ _ P n hn N
  have hS1 : 1 ≤ P.S.card := Finset.card_pos.2 ⟨_, P.root_mem⟩
  have hn1 : 1 ≤ n := le_trans hS1 hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hSn : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
  -- the per-scale objects
  set ch : ℕ → ℝ := fun h => 1 / (2 * (((2 * A * h : ℕ) : ℝ) + 1)) with hch
  set Ψh : ℕ → DirectedProblem V d → List V → ℝ :=
    fun h => forePsi (foreT P C₀ K₁ h) (2 * A * h) with hΨh
  set Mf : ℕ → Word d N → ℝ := fun h w =>
    liveMax P.bareLiveP (fun _ w' => Ψh h P (barePath P w')) N w with hMf
  set Mr : ℕ → Word d N → ℝ := fun h w =>
    liveMax P.bareLiveP (fun _ w' => revPsi P (Ψh h) (barePath P w')) N w with hMr
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn1⟩⟩
  set g : ℕ → Word d N → ℝ := fun h w => ch h / 2 * (Mf h w + Mr h w) with hg
  set Z : Word d N → ℝ := fun w => 1 + (Finset.Icc 1 n).sup' hne (fun h => g h w) with hZ
  -- basic facts
  have hch0 : ∀ h, 0 < ch h := fun h => by simp only [hch]; positivity
  have hch1 : ∀ h, ch h ≤ 1 := fun h => by
    simp only [hch]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ((2 * A * h : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hMf0 : ∀ h w, 0 ≤ Mf h w := fun h w => liveMaxFrom_nonneg _ _ _ _ _
  have hMr0 : ∀ h w, 0 ≤ Mr h w := fun h w => liveMaxFrom_nonneg _ _ _ _ _
  have hg0 : ∀ h w, 0 ≤ g h w := fun h w => by
    simp only [hg]; exact mul_nonneg (by linarith [hch0 h]) (add_nonneg (hMf0 h w) (hMr0 h w))
  have hgZ : ∀ h ∈ Finset.Icc 1 n, ∀ w, g h w ≤ Z w - 1 := fun h hh w => by
    simp only [hZ]; have := Finset.le_sup' (fun h => g h w) hh; linarith
  have hZ1 : ∀ w, 1 ≤ Z w := fun w => by
    have := hgZ 1 (Finset.mem_Icc.2 ⟨le_rfl, hn1⟩) w; linarith [hg0 1 w]
  -- exponential moments per scale
  set K₀ : ℝ := 2 * e1 with hK₀
  set Kr : ℝ := ((d : ℝ) + 1) * n * K₀ + K₀ with hKr
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hKr0 : 0 ≤ Kr := by positivity
  have hK0r : K₀ ≤ Kr := by
    have : 0 ≤ ((d : ℝ) + 1) * n * K₀ := by positivity
    linarith
  have hPsi : ∀ h (Q : DirectedProblem V d) (t : ℕ), ∑ w : Word d t, (if (Q.bareRun w).isSome then
      mass d t * Real.exp (ch h * Ψh h Q (barePath Q w)) else 0) ≤ K₀ := by
    intro h Q t
    refine le_trans (fore_psi_moment hd H_cond_path_mass (foreT P C₀ K₁ h) (2 * A * h) Q t) ?_
    have : Real.exp (1 / (2 * (((2 * A * h : ℕ) : ℝ) + 1))) ≤ e1 := Real.exp_le_exp.2 (hch1 h)
    linarith
  have hRev : ∀ h t, ∑ w : Word d t, (if (P.bareRun w).isSome then
      mass d t * Real.exp (ch h * revPsi P (Ψh h) (barePath P w)) else 0) ≤ Kr := by
    intro h t
    cases t with
    | zero =>
      have e : ∀ w : Word d 0, revPsi P (Ψh h) (barePath P w) = 0 := fun w => rfl
      simp only [e, mul_zero, Real.exp_zero, mul_one]
      have h1 : ∑ w : Word d 0, (if (P.bareRun w).isSome then mass d 0 else 0) ≤ 1 := by
        calc ∑ w : Word d 0, (if (P.bareRun w).isSome then mass d 0 else 0)
            ≤ ∑ _w : Word d 0, mass d 0 :=
              Finset.sum_le_sum fun w _ => by split_ifs <;> simp [mass]
          _ = 1 := by simp [mass]
      have h2 : (1 : ℝ) ≤ Kr := by
        have : (2 : ℝ) ≤ K₀ := by
          simp only [hK₀]
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        linarith
      linarith
    | succ t =>
      refine le_trans (rev_charge_proof P hd (Ψh h) (hPsi h) t) ?_
      have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      have h1 : (d : ℝ)⁻¹ * (((d : ℝ) + 1) * P.S.card) * K₀ ≤ ((d : ℝ) + 1) * P.S.card * K₀ := by
        have : 0 ≤ ((d : ℝ) + 1) * P.S.card * K₀ := by positivity
        nlinarith
      have h2 : ((d : ℝ) + 1) * P.S.card * K₀ ≤ ((d : ℝ) + 1) * n * K₀ := by
        have : 0 ≤ ((d : ℝ) + 1) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSn this) hK₀0
      linarith
  have hMfE : ∀ h, ∑ w : Word d N, mass d N * Real.exp (ch h * Mf h w) ≤
      1 + (P.S.card : ℝ) * K₀ := fun h =>
    H_pref_max P (Ψh h P) (hch0 h).le (fun l => fore_psi_nonneg _ _ _ _) (fun t => hPsi h P t) N
  have hMrE : ∀ h, ∑ w : Word d N, mass d N * Real.exp (ch h * Mr h w) ≤
      1 + (P.S.card : ℝ) * Kr := fun h =>
    H_pref_max P (fun l => revPsi P (Ψh h) l) (hch0 h).le
      (fun l => fore_revPsi_nonneg P _ (fun Q π => fore_psi_nonneg _ _ _ _) l) (hRev h) N
  have hgE : ∀ h, ∑ w : Word d N, mass d N * Real.exp (g h w) ≤ 1 + (n : ℝ) * Kr := by
    intro h
    have hm : ∀ w : Word d N, 0 ≤ mass d N := fun _ => by unfold mass; positivity
    calc ∑ w : Word d N, mass d N * Real.exp (g h w)
        ≤ ∑ w : Word d N, mass d N *
            ((Real.exp (ch h * Mf h w) + Real.exp (ch h * Mr h w)) / 2) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hm w)
          have := fore_exp_half_add (ch h * Mf h w) (ch h * Mr h w)
          have e : g h w = (ch h * Mf h w + ch h * Mr h w) / 2 := by simp only [hg]; ring
          rw [e]; exact this
      _ = ((∑ w : Word d N, mass d N * Real.exp (ch h * Mf h w)) +
            ∑ w : Word d N, mass d N * Real.exp (ch h * Mr h w)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ((1 + (P.S.card : ℝ) * K₀) + (1 + (P.S.card : ℝ) * Kr)) / 2 := by
          linarith [hMfE h, hMrE h]
      _ ≤ 1 + (n : ℝ) * Kr := by
          have a1 : (P.S.card : ℝ) * K₀ ≤ n * Kr :=
            mul_le_mul hSn hK0r hK₀0 (by positivity)
          have a2 : (P.S.card : ℝ) * Kr ≤ n * Kr := mul_le_mul_of_nonneg_right hSn hKr0
          linarith
  -- the total exponential moment
  have hZE : ∑ w : Word d N, mass d N * Real.exp (1 * Z w) ≤
      (2 * (n : ℝ) + 2) ^ (3 + (⌈B⌉₊ : ℝ)) := by
    have hcard : ((Finset.Icc 1 n).card : ℝ) = n := by
      rw [Nat.card_Icc]; push_cast; ring_nf
    have hpoly : e1 * ((n : ℝ) * (1 + n * Kr)) ≤ B * (n : ℝ) ^ 3 := by
      have a0 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1'
      have a1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc (n : ℝ) = n * 1 := by ring
          _ ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left a0 (by linarith)
          _ = (n : ℝ) ^ 3 := by ring
      have a2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
          _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
      have e : (n : ℝ) * (1 + n * Kr) =
          n + 2 * e1 * (((d : ℝ) + 1) * n ^ 3 + n ^ 2) := by simp only [hKr, hK₀]; ring
      have b : (n : ℝ) * (1 + n * Kr) ≤ (1 + 2 * e1 * ((d : ℝ) + 2)) * (n : ℝ) ^ 3 := by
        rw [e]
        have : 0 ≤ 2 * e1 := by positivity
        nlinarith
      calc e1 * ((n : ℝ) * (1 + n * Kr)) ≤ e1 * ((1 + 2 * e1 * ((d : ℝ) + 2)) * (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left b he10.le
        _ = B * (n : ℝ) ^ 3 := by simp only [hB]; ring
    have hpow : B * (n : ℝ) ^ 3 ≤ (2 * (n : ℝ) + 2) ^ (3 + (⌈B⌉₊ : ℝ)) := by
      have ecast : (3 + (⌈B⌉₊ : ℝ)) = ((3 + ⌈B⌉₊ : ℕ) : ℝ) := by push_cast; ring
      rw [ecast, Real.rpow_natCast, pow_add]
      have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith
      have hk : B ≤ (2 : ℝ) ^ ⌈B⌉₊ := by
        have h1 := Nat.le_ceil B
        have h2 : (⌈B⌉₊ : ℝ) < (2 : ℝ) ^ ⌈B⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
        linarith
      have hk2 : (2 : ℝ) ^ ⌈B⌉₊ ≤ (2 * (n : ℝ) + 2) ^ ⌈B⌉₊ :=
        pow_le_pow_left₀ (by norm_num) h2n _
      have h3 : (n : ℝ) ^ 3 ≤ (2 * (n : ℝ) + 2) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
      calc B * (n : ℝ) ^ 3 ≤ (2 * (n : ℝ) + 2) ^ ⌈B⌉₊ * (2 * (n : ℝ) + 2) ^ 3 :=
            mul_le_mul (hk.trans hk2) h3 hn3 (by positivity)
        _ = (2 * (n : ℝ) + 2) ^ 3 * (2 * (n : ℝ) + 2) ^ ⌈B⌉₊ := by ring
    calc ∑ w : Word d N, mass d N * Real.exp (1 * Z w)
        = e1 * ∑ w : Word d N, mass d N *
            Real.exp ((Finset.Icc 1 n).sup' hne (fun h => g h w)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [hZ, one_mul, he1]
          rw [Real.exp_add]; ring
      _ ≤ e1 * ∑ h ∈ Finset.Icc 1 n, ∑ w : Word d N, mass d N * Real.exp (g h w) :=
          mul_le_mul_of_nonneg_left (fore_exp_sup_le _ hne g) he10.le
      _ ≤ e1 * ∑ h ∈ Finset.Icc 1 n, (1 + (n : ℝ) * Kr) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hgE h) he10.le
      _ = e1 * ((n : ℝ) * (1 + n * Kr)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ B * (n : ℝ) ^ 3 := hpoly
      _ ≤ _ := hpow
  refine ⟨Z, ⟨hZ1, hZE⟩, ?_⟩
  -- the bound at every bare-live prefix
  intro w t ht hl a ha h hh
  simp only [foreRemQ]
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hl
  have hlive : IsLive P.GS P.root (barePath P (wpre w t ht)) :=
    (bare_path_mass_spec P _ bs hbs).1
  have hremW := fore_remW_nonneg (d := d) (exH P (barePath P (wpre w t ht)))
    (exX P (barePath P (wpre w t ht))) a.1 ε A h
  have hZw := hZ1 w
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  by_cases hhn : h ≤ n
  · have hD := HD A hA V P (barePath P (wpre w t ht)) hlive a ha h hh
    have hf : Ψh h P (barePath P (wpre w t ht)) ≤ Mf h w :=
      le_trans (le_liveMax P.bareLiveP (fun _ w' => Ψh h P (barePath P w')) t (wpre w t ht) hl)
        (fore_liveMax_wpre _ _ N w t ht)
    have hr : revPsi P (Ψh h) (barePath P (wpre w t ht)) ≤ Mr h w :=
      le_trans (le_liveMax P.bareLiveP (fun _ w' => revPsi P (Ψh h) (barePath P w')) t
        (wpre w t ht) hl) (fore_liveMax_wpre _ _ N w t ht)
    have hgh := hgZ h (Finset.mem_Icc.2 ⟨hh, hhn⟩) w
    have hWc : ((2 * A * h : ℕ) : ℝ) = 2 * (A : ℝ) * h := by push_cast; ring
    have hM : Mf h w + Mr h w ≤ 4 * (2 * (A : ℝ) * h + 1) * (Z w - 1) := by
      have e : Mf h w + Mr h w = 4 * (2 * (A : ℝ) * h + 1) * g h w := by
        simp only [hg, hch, hWc]; field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hgh (by positivity)
    have hA1 : 2 * (A : ℝ) * h + 1 ≤ (2 * A + 1) * ((h : ℝ) + 1) := by
      have : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have e : (2 * (A : ℝ) + 1) * ((h : ℝ) + 1) = 2 * A * h + 1 + (2 * A + h) := by ring
      rw [e]; linarith
    have hZ0 : 0 ≤ Z w - 1 := by linarith
    have k1 : (2 * (A : ℝ) * h + 1) * (Z w - 1) ≤ (2 * A + 1) * ((h : ℝ) + 1) * Z w :=
      mul_le_mul hA1 (by linarith) hZ0 (by positivity)
    have k2 : C₄ ≤ C₄ * ((h : ℝ) + 1) * Z w := by
      have h1 : 1 ≤ ((h : ℝ) + 1) * Z w := by
        have := mul_le_mul (show (1 : ℝ) ≤ (h : ℝ) + 1 by linarith) hZw zero_le_one (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_left h1 hC₄
      linarith [show C₄ * (((h : ℝ) + 1) * Z w) = C₄ * ((h : ℝ) + 1) * Z w by ring]
    have k3 : C₃ * (Mf h w + Mr h w) ≤ 4 * C₃ * ((2 * A + 1) * ((h : ℝ) + 1) * Z w) := by
      calc C₃ * (Mf h w + Mr h w) ≤ C₃ * (4 * (2 * (A : ℝ) * h + 1) * (Z w - 1)) :=
            mul_le_mul_of_nonneg_left hM hC₃
        _ = 4 * C₃ * ((2 * (A : ℝ) * h + 1) * (Z w - 1)) := by ring
        _ ≤ 4 * C₃ * ((2 * A + 1) * ((h : ℝ) + 1) * Z w) :=
            mul_le_mul_of_nonneg_left k1 (by positivity)
    have k4 : C₃ * (Ψh h P (barePath P (wpre w t ht)) + revPsi P (Ψh h) (barePath P (wpre w t ht)))
        ≤ C₃ * (Mf h w + Mr h w) := mul_le_mul_of_nonneg_left (add_le_add hf hr) hC₃
    have hD' : foreW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) P.GS d
        (barePath P (wpre w t ht)) a.1 a.2 C₂ K₁ h ≤
        C₃ * (Ψh h P (barePath P (wpre w t ht)) + revPsi P (Ψh h) (barePath P (wpre w t ht))) + C₄ +
          C' * remW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d a.1 ε A h :=
      hD
    have k5 : (4 * C₃ * (2 * A + 1) + C₄) * ((h : ℝ) + 1) * Z w =
        4 * C₃ * ((2 * A + 1) * ((h : ℝ) + 1) * Z w) + C₄ * ((h : ℝ) + 1) * Z w := by ring
    linarith [hD', k4, k3, k2, k5]
  · push Not at hhn
    rw [fore_foreW_zero P _ a.1 a.2 C₂ hK₁ (le_trans hn hhn.le)]
    have : 0 ≤ (4 * C₃ * (2 * A + 1) + C₄) * ((h : ℝ) + 1) * Z w := by positivity
    have : 0 ≤ C' * remW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d
      a.1 ε A h := mul_nonneg hC' hremW
    linarith

end N
end SCForest
end CritFPTAS
