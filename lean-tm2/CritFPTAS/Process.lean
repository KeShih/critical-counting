import CritFPTAS.Vacancy
import CritFPTAS.Histories

/-!
# The concrete ordered deletion walk on a graph is a deletion tree

Source: `proof/algorithm.md` §1, `paper/parts/ratios.tex` §"Paths with ordered deletions".

A directed problem is a graph, a vertex set `S`, a root `o ∈ S`, and forward-slot functions
`slots v p : Fin d → Option V` listing (injectively, padded with `none`) the neighbours of `v`
other than the arrival vertex `p`. Coverage is required only for neighbours inside `S`, and for the
arrival marker `none` only at the root (whose degree inside `S` is therefore at most `d`).

At a live state `(R, v, p)` the letter `(π, i)` deletes `v` and the slot contents in positions
`π 0, …, π (i-1)`, then moves to the content of slot `π i` if it is a vertex still in `R`, and
fails otherwise.
-/

namespace CritFPTAS

open Finset

/-- A directed problem with fixed slot assignments. -/
structure DirectedProblem (V : Type*) [DecidableEq V] (d : ℕ) where
  G : SimpleGraph V
  decAdj : DecidableRel G.Adj
  S : Finset V
  root : V
  root_mem : root ∈ S
  slots : V → Option V → Fin d → Option V
  slot_adj : ∀ v p j u, slots v p j = some u → G.Adj v u ∧ p ≠ some u
  slot_inj : ∀ v p j k u, slots v p j = some u → slots v p k = some u → j = k
  slot_cover : ∀ v p u, u ∈ S → G.Adj v u → p ≠ some u → (p = none → v = root) →
    (∀ x, p = some x → G.Adj v x) → ∃ j, slots v p j = some u

attribute [instance] DirectedProblem.decAdj

/-- A state of the walk: remaining vertex set, current vertex, arrival vertex. -/
structure WalkState (V : Type*) where
  R : Finset V
  cur : V
  pred : Option V

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Vertices in slot positions strictly before `i` of the order `π`. -/
def earlier (st : WalkState V) (π : Equiv.Perm (Fin d)) (i : Fin d) : Finset V :=
  (Finset.univ.filter (fun j : Fin d => j < i)).biUnion
    (fun j => (P.slots st.cur st.pred (π j)).toFinset)

/-- One move of the walk. -/
def step (st : WalkState V) (ℓ : Letter d) : Option (WalkState V) :=
  match P.slots st.cur st.pred (ℓ.1 ℓ.2) with
  | none => none
  | some u =>
    if u ∈ st.R then some ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, u, some st.cur⟩ else none

/-- Run a history (most recent letter first) from the initial state. -/
def run : ∀ {t : ℕ}, Word d t → Option (WalkState V)
  | 0, _ => some ⟨P.S, P.root, none⟩
  | _ + 1, w => (run (Fin.tail w)).bind (fun st => P.step st (w 0))

/-- Live histories. -/
def live {t : ℕ} (w : Word d t) : Prop := (P.run w).isSome = true

/-- Vacancy of the current vertex in the remaining graph (`1` on dead histories). -/
noncomputable def zw (lam : ℝ) {t : ℕ} (w : Word d t) : ℝ :=
  match P.run w with
  | some st => vac P.G lam st.R st.cur
  | none => 1


/-! ### Helpers: the run on an extension, and the walk invariant -/

theorem run_root : P.run (hroot d) = some ⟨P.S, P.root, none⟩ := by
  simp [run]

theorem run_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    P.run (ext w ℓ) = (P.run w).bind (fun st => P.step st ℓ) := by
  simp only [run, ext, Fin.tail_cons, Fin.cons_zero]

theorem mem_earlier {st : WalkState V} {π : Equiv.Perm (Fin d)} {i : Fin d} {u : V} :
    u ∈ P.earlier st π i ↔ ∃ j, j < i ∧ P.slots st.cur st.pred (π j) = some u := by
  simp [earlier, Option.mem_toFinset, Option.mem_def]

theorem step_eq_some {st st' : WalkState V} {ℓ : Letter d} (h : P.step st ℓ = some st') :
    ∃ u, P.slots st.cur st.pred (ℓ.1 ℓ.2) = some u ∧ u ∈ st.R ∧
      st' = ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, u, some st.cur⟩ := by
  unfold step at h
  split at h
  · simp at h
  · rename_i u hu
    split_ifs at h with hR
    exact ⟨u, hu, hR, (Option.some.inj h).symm⟩

/-- The invariant of the walk after `t` moves. -/
structure RunInv (st : WalkState V) (t : ℕ) : Prop where
  cur_mem : st.cur ∈ st.R
  sub : st.R ⊆ P.S
  card : st.R.card + t ≤ P.S.card
  root : st.pred = none → st.cur = P.root
  pred : ∀ x, st.pred = some x → x ∉ st.R
  adj : ∀ x, st.pred = some x → P.G.Adj st.cur x

theorem run_inv : ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st → P.RunInv st t
  | 0, w, st, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨P.root_mem, subset_refl _, by simp, fun _ => rfl, (fun x hx => by cases hx),
      (fun x hx => by cases hx)⟩
  | t + 1, w, st, h => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, run_ext] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    have I := run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hne : st0.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
    have hnE : u ∉ P.earlier st0 (w 0).1 (w 0).2 := by
      intro hE
      obtain ⟨j, hj, hju⟩ := P.mem_earlier.1 hE
      have := (w 0).1.injective (P.slot_inj _ _ _ _ _ hju hu)
      exact absurd hj (by rw [this]; exact lt_irrefl _)
    have hpos : 0 < st0.R.card := Finset.card_pos.2 ⟨_, I.cur_mem⟩
    have hcard := I.card
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mem_sdiff, mem_erase]
      exact ⟨⟨hne.symm, huR⟩, hnE⟩
    · exact (sdiff_subset.trans (erase_subset _ _)).trans I.sub
    · have h1 := Finset.card_le_card
        (sdiff_subset : (st0.R.erase st0.cur) \ P.earlier st0 (w 0).1 (w 0).2 ⊆ _)
      rw [card_erase_of_mem I.cur_mem] at h1
      dsimp only
      omega
    · intro h; cases h
    · intro x hx
      cases hx
      simp
    · intro x hx
      cases hx
      exact (P.slot_adj _ _ _ _ hu).1.symm

/-! ### Helpers: successive deletion of slot contents -/

/-- Contents of the slots in positions before `i`. -/
def priorSet {V : Type*} [DecidableEq V] {n : ℕ} (s : Fin n → Option V) (i : Fin n) : Finset V :=
  (Finset.univ.filter (fun j : Fin n => j < i)).biUnion (fun j => (s j).toFinset)

/-- Vacancy of the content of position `i` after deleting the contents of earlier positions
(`1` at an empty slot). -/
noncomputable def slotVac {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (T : Finset V) {n : ℕ} (s : Fin n → Option V) (i : Fin n) : ℝ :=
  (s i).elim 1 (fun u => vac G lam (T \ priorSet s i) u)

theorem priorSet_zero {V : Type*} [DecidableEq V] {n : ℕ} (s : Fin (n + 1) → Option V) :
    priorSet s 0 = ∅ := by
  simp [priorSet]

theorem priorSet_succ {V : Type*} [DecidableEq V] {n : ℕ} (s : Fin (n + 1) → Option V)
    (i : Fin n) : priorSet s i.succ = (s 0).toFinset ∪ priorSet (fun j => s j.succ) i := by
  ext x
  simp only [priorSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨j, hj, hx⟩
    cases j using Fin.cases with
    | zero => exact Or.inl hx
    | succ j => exact Or.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, hx⟩
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact ⟨0, Fin.succ_pos i, hx⟩
    · exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hj, hx⟩

theorem seqVac_filterMap {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : ∀ {n : ℕ} (T : Finset V) (s : Fin n → Option V),
    seqVac G lam T ((List.ofFn s).filterMap id) = ∏ i, slotVac G lam T s i
  | 0, T, s => by simp [seqVac]
  | n + 1, T, s => by
    rw [List.ofFn_succ, Fin.prod_univ_succ]
    have key : ∀ T' : Finset V, T' = T \ (s 0).toFinset →
        ∏ i : Fin n, slotVac G lam T' (fun j => s j.succ) i =
          ∏ i : Fin n, slotVac G lam T s i.succ := by
      rintro T' rfl
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [slotVac, priorSet_succ]
      rw [show T \ ((s 0).toFinset ∪ priorSet (fun j => s j.succ) i) =
          (T \ (s 0).toFinset) \ priorSet (fun j => s j.succ) i by
        ext x; simp only [mem_sdiff, mem_union]; tauto]
    cases h0 : s 0 with
    | none =>
      rw [List.filterMap_cons_none (f := id) rfl, seqVac_filterMap G lam T,
        key T (by simp [h0])]
      simp [slotVac, h0]
    | some u =>
      rw [List.filterMap_cons_some (f := id) rfl, seqVac, seqVac_filterMap G lam,
        key (T.erase u) (by ext; simp [h0]; tauto)]
      simp [slotVac, h0, priorSet_zero]

theorem live_root : P.live (hroot d) := by
  simp [live, run_root]

theorem live_of_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) (h : P.live (ext w ℓ)) : P.live w := by
  unfold live at h ⊢
  rw [run_ext] at h
  cases hr : P.run w with
  | none => simp [hr] at h
  | some st => rfl

/-- No live history has length `|S|`: every move deletes the current vertex. -/
theorem not_live_card (w : Word d P.S.card) : ¬ P.live w := by
  intro h
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 h
  have I := P.run_inv w st hst
  have h1 := Finset.card_pos.2 ⟨_, I.cur_mem⟩
  have h2 := I.card
  omega

theorem zw_pos {lam : ℝ} (hl : 0 ≤ lam) {t : ℕ} (w : Word d t) : 0 < P.zw lam w := by
  unfold zw
  split
  · exact vac_pos hl _ _
  · exact one_pos

theorem zw_le_one {lam : ℝ} (hl : 0 ≤ lam) {t : ℕ} (w : Word d t) : P.zw lam w ≤ 1 := by
  unfold zw
  split
  · exact vac_le_one hl _ _
  · exact le_rfl

open Classical in
/-- **(A1) on the concrete walk**, at the critical activity: for every live history and order,
`1/z = 1 + (dq)⁻¹ ∏_j (z_j / q)` with `z_j = 1` at failed children. -/
theorem recurrence (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.live w)
    (π : Equiv.Perm (Fin d)) :
    1 / P.zw (lamc d) w = 1 + 1 / ((d : ℝ) * qd d) *
      ∏ j : Fin d, ((if P.live (ext w (π, j)) then P.zw (lamc d) (ext w (π, j)) else 1) / qd d) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  have I := P.run_inv w st hst
  set s : Fin d → Option V := fun j => P.slots st.cur st.pred (π j) with hs_def
  have hzc : ∀ j : Fin d, (if P.live (ext w (π, j)) then P.zw (lamc d) (ext w (π, j)) else 1) =
      slotVac P.G (lamc d) (st.R.erase st.cur) s j := by
    intro j
    have hrun : P.run (ext w (π, j)) = P.step st (π, j) := by rw [run_ext, hst]; rfl
    have hprior : priorSet s j = P.earlier st π j := rfl
    simp only [live, zw, hrun, slotVac, hprior]
    unfold step
    dsimp only
    cases hj : P.slots st.cur st.pred (π j) with
    | none => simp [hs_def, hj]
    | some u =>
      by_cases huR : u ∈ st.R
      · simp [hs_def, hj, huR]
      · simp only [hs_def, hj, huR, if_false, Option.isSome_none, Bool.false_eq_true,
          Option.elim_some]
        exact (vac_of_not_mem (lamc_pos hd).le (by simp [huR])).symm
  have hz : P.zw (lamc d) w = vac P.G (lamc d) st.R st.cur := by simp [zw, hst]
  have hnb : ∀ u ∈ st.R.erase st.cur, u ∈ (List.ofFn s).filterMap id ↔ P.G.Adj st.cur u := by
    intro u hu
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, hau⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      exact (P.slot_adj _ _ _ _ hau).1
    · intro hadj
      have huR := (mem_erase.1 hu).2
      obtain ⟨j, hj⟩ := P.slot_cover st.cur st.pred u (I.sub huR) hadj
        (fun h => I.pred u h huR) I.root I.adj
      exact ⟨s (π.symm j), List.mem_ofFn.2 ⟨_, rfl⟩, by simp [s, hj]⟩
  rw [hz, inv_vac_eq (lamc_pos hd).le I.cur_mem _ hnb, seqVac_filterMap]
  simp only [hzc]
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, lamc_eq hd]
  field_simp
  ring

/-- The concrete walk as an abstract deletion tree. -/
noncomputable def toTree (hd : 2 ≤ d) : DeletionTree d P.S.card where
  live := fun w => P.live w
  live_root := P.live_root
  live_of_ext := P.live_of_ext
  not_live_N := P.not_live_card
  z := fun w => P.zw (lamc d) w
  z_pos := fun w _ => P.zw_pos (lamc_pos hd).le w
  z_le_one := fun w _ => P.zw_le_one (lamc_pos hd).le w
  recurrence := fun w hw π => P.recurrence hd w hw π

/-- The root value of the tree is the vacancy of the directed problem. -/
theorem toTree_z_root (hd : 2 ≤ d) :
    (P.toTree hd).z (hroot d) = vac P.G (lamc d) P.S P.root := by
  show P.zw (lamc d) (hroot d) = _
  simp [zw, run_root]

end DirectedProblem

end CritFPTAS
