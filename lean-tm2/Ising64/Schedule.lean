import Ising64.Configure
import DegreeFree.Ising.Correct
import Mathlib.Data.Nat.Size

/-! The schedule is selected using only the vertex count and the
inverse accuracy. A claimed maximum degree is never used as an array dimension. -/
namespace FPTASBoth.Ising.Explicit
open Finset CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Walks.Ising.Final FPTASBoth.Ising.Uniform

def scale (n q : ℕ) : ℕ := ((n+3)*(q+1)).size

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ) (q : ℕ)

theorem scale_pos (n q : ℕ) : 1 ≤ scale n q := Nat.size_pos.mpr (by positivity)

theorem unit_lower (n q : ℕ) : (n+3)*(q+1) ≤ unitSize (scale n q) :=
  (Nat.lt_size_self _).le

theorem unit_upper (n q : ℕ) : unitSize (scale n q) ≤ 2*((n+3)*(q+1)) := by
  have h : scale n q - 1 < ((n+3)*(q+1)).size := Nat.sub_lt (scale_pos _ _) (by decide)
  have h' : scale n q = scale n q - 1 + 1 := by have := scale_pos n q; omega
  unfold unitSize
  rw [h',pow_succ',mul_le_mul_iff_right₀ (by norm_num : 0 < (2:ℕ))]
  exact Nat.lt_size.mp h

theorem edge_count : (ofGraph G β q).2.1.length = G.edgeFinset.card := by
  change ((simpleEdges G).map (row β)).length = _
  rw [List.length_map]
  simpa using sum_simpleEdges G (fun _ => (1 : ℕ)) (fun _ => 1) (fun _ _ _ => rfl)

theorem edges_le : G.edgeFinset.card ≤ n^2 := by
  have h : (simpleEdges G).length ≤ n^2 := by
    rw [simpleEdges_eq]
    exact (List.length_filter_le _ _).trans (by simp [List.length_product,pow_two])
  rw [← edge_count G (fun _ => 1) 1]
  simpa [ofGraph] using h

theorem band_le : band (ofGraph G β q) ≤ n+3 := by
  apply (band_spec _ _).mpr
  refine ⟨by omega,fun i hi => ?_⟩
  rw [degree_ofGraph G β q ⟨i,hi⟩]
  have := G.degree_lt_card_verts ⟨i,hi⟩
  rw [Fintype.card_fin] at this
  omega

theorem graph_size :
    Fits (ofGraph G β q).2.1.length (block (ofGraph G β q)) q (scale n q) := by
  refine ⟨scale_pos _ _,?_,?_⟩
  · unfold block
    exact le_trans (Nat.sub_le _ _) ((band_le G β q).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < q+1)).trans (unit_lower n q)))
  · rw [edge_count]
    refine le_trans ?_ (Nat.pow_le_pow_left (unit_lower n q) 2)
    rw [mul_pow]
    exact Nat.mul_le_mul (le_trans (Nat.add_le_add_right (edges_le G) 1) (by rw [show (n+3)^2 = n^2+6*n+9 by ring]; omega)) (by nlinarith)

#print axioms graph_size
end FPTASBoth.Ising.Explicit
