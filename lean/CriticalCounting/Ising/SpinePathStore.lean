import CriticalCounting.Ising.SpinePacketTable

/-!
# A materialized array with varying word lengths

All dimensions are stored as strict finite lists. Reading one ID cannot
call a partially applied solver. The three fallback branches are solely
for malformed arrays and do not occur after journal.

Integration notes (review). Scope (review 2026-12-13). Data-layout bookkeeping only. PathStore is a triple-nested List of (symbol, Option (Fin N × Fin M)) cells. The child ID type is specialized to Fin N × Fin M with the store's own N, M, matching SpinePlan's I = Fin NP × Fin M; the proofs do not use this. viewStore reads it as PacketQ.Paths with a fixed fallback cell. Proved: viewStore s (journal u) = u (lookup), so journal is injective; layer/sample/position lengths N, M, (k+1)(arity s+1); count(journal u) ≤ N·M·N·(arity s+1) (cells, not bits). The exact count is M(arity s+1)N(N+1)/2. 'The fallback does not occur after journal' means exactly lookup. Not proved: a well-shapedness predicate and the converse journal (viewStore s a) = a. Without it, a store built row-by-row by a producer (as the journal docstring allows) is not linked to any Paths function. Also not proved: any link to Route.Program/run/freeze/Snapshot (SpineMaterialize, whose save/view this mirrors for dependent word lengths), to PathPay.weights/PathPool, or to PacketQ.direct_graph (u := viewStore s a, with hu still tying rows to the noncomputable reference tables, not to the compiled archive). 'Strict' and 'cannot call a partially applied solver' describe intended compiled behaviour, not a theorem; journal of a noncomputable u is noncomputable. No cost model exists in this project.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-path-store (sha256 863a6ccd...; #print lines removed); rechecked here.
-/
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.PacketQ.Direct
open Retain Proposal

abbrev PathStore (V E : Type) (Δ B N M : ℕ) (s : PlaneShape) :=
  List (List (List (Lift.Symbol (Option (XDart V E Δ)) (arity s) B × Option (Fin N × Fin M))))

def viewStore {V E : Type} {Δ B N M : ℕ} (s : PlaneShape)
    (u : PathStore V E Δ B N M s) : PacketQ.Paths V E (Fin N × Fin M) Δ B N M s :=
  fun k i j =>
    let row := (u[k.val]?).getD []
    let word := (row[i.val]?).getD []
    (word[j.val]?).getD ((none,(none,0,false)),none)

variable {V E : Type} {Δ B N M : ℕ} {s : PlaneShape}
  (u : PacketQ.Paths V E (Fin N × Fin M) Δ B N M s)

/-- Reference data layout. The producing code may build each complete
row directly rather than applying the function once per letter. -/
def journal : PathStore V E Δ B N M s :=
  List.ofFn fun k => List.ofFn fun i => List.ofFn (u k i)

theorem lookup : viewStore s (journal u) = u := by
  funext k i j
  unfold viewStore journal
  simp only [List.getElem?_ofFn, dif_pos k.isLt, dif_pos i.isLt, dif_pos j.isLt,
    Option.getD_some]

theorem injective :
    Function.Injective (journal (V := V) (E := E) (Δ := Δ) (B := B) (N := N) (M := M) (s := s)) := by
  intro a b h
  rw [← lookup a, ← lookup b, h]

theorem layers : (journal u).length = N := List.length_ofFn

theorem samples (k : Fin N) :
    (((journal u)[k.val]?).getD []).length = M := by
  rw [journal, List.getElem?_ofFn, dif_pos k.isLt]
  exact List.length_ofFn

theorem positions (k : Fin N) (i : Fin M) :
    (((((journal u)[k.val]?).getD [])[i.val]?).getD []).length =
      (k.val+1)*(arity s+1) := by
  simp only [journal, List.getElem?_ofFn, dif_pos k.isLt, dif_pos i.isLt,
    Option.getD_some, List.length_ofFn]

/-- Number of stored symbol cells in the actual returned root paths,
excluding the auxiliary bottom-up archives used to produce them. -/
def count (a : PathStore V E Δ B N M s) :=
  ∑ k : Fin N, ∑ i : Fin M, ((((a[k.val]?).getD [])[i.val]?).getD []).length

theorem count_bound :
    count (journal u) ≤ N * (M * (N * (arity s + 1))) := by
  calc
    _ ≤ ∑ _k : Fin N, ∑ _i : Fin M, N * (arity s + 1) := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
      rw [positions]
      exact Nat.mul_le_mul_right _ k.isLt
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end CriticalCounting.Ising.Spine.PacketQ.Direct
