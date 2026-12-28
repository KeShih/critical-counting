import CritFPTAS.Process

/-!
# Every query of the counting reduction is a directed problem

Source: `proof/algorithm.md` §1 ("fixed linear neighbour lists", padding to `d` slots) and §5 (each
neighbour queried after deleting the eliminated vertex has at most `d` remaining neighbours).

Given fixed duplicate-free neighbour lists `nbl v` of length at most `d+1`, a vertex set `T` and a
root `u ∈ T` with at most `d` neighbours in `T`, we build slot functions: at the root (arrival marker
`none`) the slots list the neighbours inside `T`; after arriving from `x` they list `nbl v` with `x`
removed. The resulting `DirectedProblem` has graph `G` (definitionally, with the given decidability
instance), vertex set `T` and root `u`.
-/

namespace CritFPTAS

open Finset

variable {V : Type*} [DecidableEq V]

/-- The slot list of `v` for arrival marker `p`. -/
def slotList (nbl : V → List V) (T : Finset V) (v : V) : Option V → List V
  | none => (nbl v).filter (fun x => decide (x ∈ T))
  | some x => (nbl v).erase x

theorem slotList_nodup (nbl : V → List V) (hnodup : ∀ v, (nbl v).Nodup) (T : Finset V) (v : V) :
    ∀ p, (slotList nbl T v p).Nodup
  | none => (hnodup v).filter _
  | some x => (hnodup v).erase x

theorem slotList_mem (nbl : V → List V) (T : Finset V) (v : V) :
    ∀ p y, y ∈ slotList nbl T v p → y ∈ nbl v
  | none, _, h => (List.mem_filter.mp h).1
  | some _, _, h => List.mem_of_mem_erase h

omit [DecidableEq V] in
/-- Index of a member of a list as an element of `Fin d`, when the list is short. -/
private theorem slotList_exists_index {l : List V} {d : ℕ} (hl : l.length ≤ d) {y : V} (hy : y ∈ l) :
    ∃ j : Fin d, l[(j : ℕ)]? = some y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact ⟨⟨i, lt_of_lt_of_le hi hl⟩, List.getElem?_eq_getElem hi⟩

/-- The directed problem built from neighbour lists. -/
def DirectedProblem.ofLists {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (nbl : V → List V)
    (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1)
    (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d) :
    DirectedProblem V d where
  G := G
  decAdj := inferInstance
  S := T
  root := u
  root_mem := hu
  slots := fun v p j => (slotList nbl T v p)[(j : ℕ)]?
  slot_adj := by
    intro v p j u' h
    have hmem : u' ∈ slotList nbl T v p := List.mem_of_getElem? h
    refine ⟨(hnbl v u').mp (slotList_mem nbl T v p u' hmem), ?_⟩
    cases p with
    | none => simp
    | some x =>
      intro hxu
      cases hxu
      exact ((hnodup v).mem_erase_iff.mp hmem).1 rfl
  slot_inj := by
    intro v p j k u' h1 h2
    obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp h2
    exact Fin.ext ((slotList_nodup nbl hnodup T v p).getElem_inj_iff.mp (hj'.trans hk'.symm))
  slot_cover := by
    intro v p u' huT hadj hp hroot hx
    cases p with
    | none =>
      obtain rfl := hroot rfl
      apply slotList_exists_index _ _
      · have hnd : ((nbl v).filter (fun x => decide (x ∈ T))).Nodup := (hnodup v).filter _
        have hfs : ((nbl v).filter (fun x => decide (x ∈ T))).toFinset = T.filter (G.Adj v) := by
          ext y
          simp [hnbl, and_comm]
        show ((nbl v).filter (fun x => decide (x ∈ T))).length ≤ d
        rw [← List.toFinset_card_of_nodup hnd, hfs]
        exact hdir
      · show u' ∈ (nbl v).filter (fun x => decide (x ∈ T))
        exact List.mem_filter.mpr ⟨(hnbl v u').mpr hadj, decide_eq_true huT⟩
    | some x =>
      have hxv : x ∈ nbl v := (hnbl v x).mpr (hx x rfl)
      apply slotList_exists_index _ _
      · show ((nbl v).erase x).length ≤ d
        rw [List.length_erase_of_mem hxv]
        have := hdeg v
        omega
      · show u' ∈ (nbl v).erase x
        have hne : u' ≠ x := fun h => hp (h ▸ rfl)
        exact (List.mem_erase_of_ne hne).mpr ((hnbl v u').mpr hadj)

theorem DirectedProblem.ofLists_vac {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (T : Finset V) (u : V) (hu : u ∈ T)
    (hdir : (T.filter (G.Adj u)).card ≤ d) (lam : ℝ) :
    vac (DirectedProblem.ofLists (d := d) G nbl hnbl hnodup hdeg T u hu hdir).G lam
        (DirectedProblem.ofLists (d := d) G nbl hnbl hnodup hdeg T u hu hdir).S
        (DirectedProblem.ofLists (d := d) G nbl hnbl hnodup hdeg T u hu hdir).root =
      vac G lam T u := rfl

end CritFPTAS
