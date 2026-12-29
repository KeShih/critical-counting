import CriticalCounting.Walks.HardCore.SampleRun
import CriticalCounting.HardCore.Main

/-!
# Walks/HardCore/AlgGraph: directed-query data from a raw graph

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3 (before
(3.1)):

> The occupancy odds equal `λ` times the probability that all neighbors are vacant after deleting
> the vertex. Factor this joint vacancy probability by testing the neighbors in a fixed order. A
> child query deletes the parent and all earlier neighbors. Fix the order of the neighbors once.
> In a directed query omit the incoming edge and keep slots even for erased neighbors.
> …
> The top vertex may have `Δ` children. Use its inverse vacancy probability
> `1 + λ ∏_i sech² y_i` just once per vertex deletion. These ratios telescope to the partition
> function.

## Contents (all data computable)

* `nbrList G v`: the neighbours of `v` in increasing order (the fixed neighbour order);
  `length_nbrList`: its length is `deg v`; `nodup_nbrList`.
* `DegOK G d`: every vertex has at most `d + 1 = Δ` neighbours (decidable);
  `degOK_of_degree_le`: it follows from `deg v ≤ Δ`.
* `portNum G d hdeg : PortNumbering G d`: port `i` of `v` carries the `i`-th neighbour
  (`none` beyond the degree); `portInj_portNum`: `PortInj` (distinct ports carry distinct
  neighbours), the hypothesis under which HC-sample's computable process agrees with
  `PortNumbering.runF`.
* `rootChildC P S v i`: a computable copy of `PortNumbering.rootChild` (the directed root through
  port `i` of the deleted vertex `v`, earlier ports' neighbours erased), using the computable
  back port `Sample.bport`; `rootChildC_eq`: equal to `rootChild` under `PortInj P`.
* `vertList n = [0, …, n − 1]`, the deletion order (`nodup_vertList`, `toFinset_vertList`).

## Deviations

* The paper's input is a graph with a fixed neighbour order; here the order is the increasing
  order of `Fin n`.
* Deleted vertices are not removed from the port numbering: earlier deletions are encoded in the
  alive set of the directed state (as in `HardCore/Main.lean`); the slot order is the one of
  the original graph ("keep slots even for erased neighbors").  The Python reference instead
  rebuilds the adjacency lists of the remaining graph before each deletion.
-/

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting

/-! ### Port numbering of a graph on `Fin n` -/

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The neighbours of `v` in increasing order. -/
def nbrList (v : Fin n) : List (Fin n) := (List.finRange n).filter fun u => G.Adj v u

lemma mem_nbrList {v u : Fin n} : u ∈ nbrList G v ↔ G.Adj v u := by
  simp [nbrList]

lemma nodup_nbrList (v : Fin n) : (nbrList G v).Nodup := (List.nodup_finRange n).filter _

lemma length_nbrList (v : Fin n) : (nbrList G v).length = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (nodup_nbrList G v)]
  congr 1
  ext u
  simp [mem_nbrList]

/-- Every vertex has at most `d + 1` neighbours. -/
def DegOK (d : ℕ) : Prop := ∀ v, (nbrList G v).length ≤ d + 1

instance (d : ℕ) : Decidable (DegOK G d) := by unfold DegOK; infer_instance

lemma degOK_of_degree_le {d : ℕ} (h : ∀ v, G.degree v ≤ d + 1) : DegOK G d := fun v => by
  rw [length_nbrList]; exact h v

/-- The port numbering: port `i` of `v` carries the `i`-th neighbour of `v`. -/
def portNum (d : ℕ) (hdeg : DegOK G d) : PortNumbering G d where
  nbr v i := (nbrList G v)[(i : ℕ)]?
  adj_iff v u := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ((mem_nbrList G).mpr h)
      have hk' : k < (nbrList G v).length := by
        obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.mp hk
        exact hh
      exact ⟨⟨k, lt_of_lt_of_le hk' (hdeg v)⟩, hk⟩
    · rintro ⟨i, hi⟩
      exact (mem_nbrList G).mp (List.mem_of_getElem? hi)

lemma portNum_nbr (d : ℕ) (hdeg : DegOK G d) (v : Fin n) (i : Fin (d + 1)) :
    (portNum G d hdeg).nbr v i = (nbrList G v)[(i : ℕ)]? := rfl

/-- Distinct ports carry distinct neighbours. -/
theorem portInj_portNum (d : ℕ) (hdeg : DegOK G d) : PortInj (portNum G d hdeg) := by
  intro v i j u hi hj
  rw [portNum_nbr] at hi hj
  have hlt : (i : ℕ) < (nbrList G v).length := by
    obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.mp hi
    exact hh
  have := (List.getElem?_inj hlt (nodup_nbrList G v)).mp (hi.trans hj.symm)
  exact Fin.ext this

/-- The deletion order `0, 1, …, n − 1`. -/
def vertList (n : ℕ) : List (Fin n) := List.finRange n

lemma nodup_vertList (n : ℕ) : (vertList n).Nodup := List.nodup_finRange n

lemma toFinset_vertList (n : ℕ) : (vertList n).toFinset = univ := by
  ext v; simp [vertList]

end Graph

/-! ### Computable directed roots -/

section Root

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- Computable directed root through port `i` of the deleted vertex `v` (alive set `S`). -/
def rootChildC (S : Finset V) (v : V) (i : Fin (d + 1)) : Option (HState V d) :=
  (P.nbr v i).bind fun u =>
    if u ∈ P.rootChildSet S v i then some ⟨P.rootChildSet S v i, u, Sample.bport P u v⟩ else none

theorem rootChildC_eq (hP : PortInj P) (S : Finset V) (v : V) (i : Fin (d + 1)) :
    rootChildC P S v i = P.rootChild S v i := by
  simp [rootChildC, PortNumbering.rootChild, Sample.bport_eq P hP]

end Root

end CriticalCounting.Walks.HardCore.Alg
