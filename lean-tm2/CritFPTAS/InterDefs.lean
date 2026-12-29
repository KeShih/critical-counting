import CritFPTAS.Intersection
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Finite.List

/-!
# Definitions of `IntersectionBound` (paths, weights, binary-matrix quantities)

Moved verbatim (same namespace `CritFPTAS.IntersectionBound`, same names and bodies) from
`CritFPTAS.IntersectionBound`, so that the helper files proving its lemmas (`InterWalk`,
`InterSwitch`, `InterMarks`, `InterTail`) can use them without an import cycle.
-/

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

/-! ## Paths and weights -/

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- An oriented vertex-simple path (length `0` allowed) as a vertex list. -/
def IsSPath (P : List V) : Prop := P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj

theorem finite_spaths : {P : List V | IsSPath G P}.Finite := by
  apply (List.finite_length_le V (Fintype.card V)).subset
  intro P hP
  exact hP.2.1.length_le_card

/-- All oriented vertex-simple paths of `G`. -/
noncomputable def spaths : Finset (List V) := (finite_spaths G).toFinset

theorem mem_spaths {P : List V} : P ∈ spaths G ↔ IsSPath G P := by
  simp [spaths]

/-- Length in edges. -/
def plen (P : List V) : ℕ := P.length - 1

/-- `w(P) = d^{-|P|}`. -/
noncomputable def wt (d : ℕ) (P : List V) : ℝ := ((d : ℝ)⁻¹) ^ plen P

/-- `|V(P) ∩ V(Q)|`. -/
def common (P Q : List V) : ℕ := (P.toFinset ∩ Q.toFinset).card

/-- Probability, for the nonbacktracking walk with `d` slots started on the dart `(u₀, u₁)`, of
the set of simple paths of length `l ≥ 1` starting with that dart and satisfying `E`. -/
noncomputable def walkMass (d : ℕ) (u₀ u₁ : V) (l : ℕ) (E : List V → Prop) [DecidablePred E] : ℝ :=
  ∑ Q ∈ (spaths G).filter (fun Q => Q.take 2 = [u₀, u₁] ∧ plen Q = l ∧ E Q),
    (fun _ => ((d : ℝ)⁻¹) ^ (l - 1)) Q

end Paths

/-! ## Binary matrices -/

section Binary

/-- `N(M) = #{S : det M[S,S] = 1}` (the empty determinant is `1`). -/
noncomputable def Nm {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ :=
  (univ.filter (fun S : Finset (Fin k) =>
    Matrix.det (M.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)) = 1)).card

/-- Rank of the cut submatrix `M[L, R]`. -/
noncomputable def cutRank {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) (L R : Finset (Fin k)) : ℕ :=
  (M.submatrix (Subtype.val : L → Fin k) (Subtype.val : R → Fin k)).rank

/-- `b(M) = max_{L ∩ R = ∅} rank M[L, R]`. -/
noncomputable def bcut {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ :=
  (univ.filter (fun LR : Finset (Fin k) × Finset (Fin k) => Disjoint LR.1 LR.2)).sup
    (fun LR => cutRank M LR.1 LR.2)

/-- The surplus `s = log₂ N(M) − dim ker (M + I)` (`eq:surplus`). -/
noncomputable def surplus {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℝ :=
  Real.logb 2 (Nm M) - nullity (M + 1)

end Binary

/-- `2^{s(P,Q)} = N(M) / 2^a` for the mark matrix `M` of `(P, Q)`. -/
noncomputable def twoPowS {V : Type*} [DecidableEq V] (P Q : List V) : ℝ :=
  (Nm (decomp P Q).sk.M : ℝ) / 2 ^ (decomp P Q).sk.a

/-- The number of indices `i < k - 1` with `|π_i − π_{i+1}| > 1`. -/
noncomputable def gaps {k : ℕ} (sk : Skel k) : ℕ :=
  (univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
    1 < Int.natAbs ((sk.π i : ℕ) - (sk.π ⟨i.val + 1, h⟩ : ℕ) : ℤ))).card

end CritFPTAS.IntersectionBound
