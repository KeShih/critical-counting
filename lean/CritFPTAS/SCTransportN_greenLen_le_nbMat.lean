import CritFPTAS.SCTransportStmts
import CritFPTAS.WalksPaths

/-!
# SC-TRANSPORT-A node [GN] `greenLen_le_nbMat`: proof from [NB]

`greenLen_le_nbMat_proof.{u} hd h_nbMat_walk : GNStmt.{u} d`, where `GNStmt.{u} d` is the Prop form
of the frozen node `SCTransport.greenLen_le_nbMat` (`SCTransportStmts`; identity checked by `rfl` in
`StmtCheck.lean`) and the single `may_assume` statement of report §14 is the explicit hypothesis
`NBStmt.{u} d` (frozen node `nbMat_walk`: `nbMat G d j v w = walkP σ j v w` for every slot labelling
`σ`). Source: transport.md §2, "On nonnegative inputs `G_j ≤ C N_j` entrywise"; G2 §2.3:
"`G_j ≤ ((d+1)/d) N_j` is immediate: simple paths are NB walks".

Proof. Fix a slot labelling `σ` (`Walks.exists_slotLabel`). A simple path `x → y` of length `j`,
reversed, is a live prefix from `x` with head `y` of length `j + 1` (`Walks.sum_path_eq_sum_live`),
whose weight is `π = 1` for `j = 0` and `π = (d+1)⁻¹ d^{-(j-1)}` for `j ≥ 1` (`Walks.liveWt`). Since
`d^{-j} ≤ ((d+1)/d) π` (equality for `j ≥ 1`), `G_j(y,x) ≤ ((d+1)/d) S_j(x,y)` (`Walks.Ssurv`), and
`S_j ≤ walkP σ j` (`Walks.Ssurv_le_walkP`). Path reversal gives `G_j(x,y) = G_j(y,x)`, and [NB]
gives `walkP σ j x y = N_j(x,y)`.

Reused (exact names): `Walks.exists_slotLabel`, `Walks.sum_path_eq_sum_live`, `Walks.mem_liveSet`,
`Walks.IsLive`, `Walks.liveWt`, `Walks.Ssurv`, `Walks.Ssurv_le_walkP`; the reversal proof is adapted
from `SCGreen.greenLe_symm`. Imports only `SCTransportStmts` (definitions; no open statement) and
the root module `WalksPaths`. AI work, not human-reviewed.
-/

namespace CritFPTAS
namespace SCTransport

open Finset Walks

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Reversal of paths: `G_l(x,y) = G_l(y,x)` (adapted from `SCGreen.greenLe_symm`). -/
lemma gn_greenLen_symm (l : ℕ) (x y : V) : greenLen G d l x y = greenLen G d l y x := by
  unfold greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse]

/-- Simple paths of length `j` are live prefixes: `G_j(y,x) ≤ ((d+1)/d) S_j(x,y)`. -/
lemma gn_greenLen_le_Ssurv (hd : 1 ≤ d) (j : ℕ) (x y : V) :
    greenLen G d j y x ≤ ((d : ℝ) + 1) / d * Ssurv G d j x y := by
  have hpath := sum_path_eq_sum_live G (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) y x
  have hL : greenLen G d j y x =
      ∑ p : G.Path y x, (if p.1.length = j then ((d : ℝ)⁻¹) ^ p.1.length else 0) := by
    unfold greenLen; rw [Finset.sum_filter]
  rw [hL, hpath]
  unfold Ssurv
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlive := (mem_liveSet G).1 hl
  have hne : l ≠ [] := by
    rintro rfl
    simp [IsLive] at hlive
  have hpos : 1 ≤ l.length := List.length_pos_iff.2 hne
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hh : l.head? = some y
  · by_cases hj : l.length = j + 1
    · have hlj : l.length - 1 = j := by omega
      rw [if_pos hh, if_pos hlj, if_pos ⟨hj, hh⟩, hlj]
      unfold liveWt
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hk : l.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ l.length - 1 = j := by omega
      rw [if_pos hh, if_neg hlj, if_neg (fun h => hj h.1), mul_zero]
  · rw [if_neg hh, if_neg (fun h => hh h.2), mul_zero]

end helpers

/-- **[GN]** `G_j ≤ ((d+1)/d) N_j` from [NB] (transport.md §2: "On nonnegative inputs `G_j ≤ C N_j`
entrywise"; G2 §2.3: "simple paths are NB walks"). -/
theorem greenLen_le_nbMat_proof.{u} {d : ℕ} (hd : 2 ≤ d) (h_nbMat_walk : NBStmt.{u} d) :
    GNStmt.{u} d := by
  intro V _ _ G _ hdeg j x y
  obtain ⟨σ⟩ := exists_slotLabel G d hdeg
  rw [h_nbMat_walk hdeg σ j x y, gn_greenLen_symm G d j x y]
  refine (gn_greenLen_le_Ssurv G d (by omega) j x y).trans ?_
  exact mul_le_mul_of_nonneg_left (Ssurv_le_walkP σ (by omega) j x y) (by positivity)

section verbatim

universe u

-- The binder name `hdeg` is kept as in the frozen text.
set_option linter.unusedVariables false

/-- The Prop forms are the frozen texts: `GNStmt.{u} d` and `NBStmt.{u} d` unfold to the statements
of `greenLen_le_nbMat` and `nbMat_walk` (`SCTransportNodes.lean:135,143`, sha `bc8fbc2d…`) after
`{d : ℕ} (hd : 2 ≤ d)`, with `Type*` written `Type u`. -/
example {d : ℕ} : GNStmt.{u} d = ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ)
    (x y : V), greenLen G d j x y ≤ ((d : ℝ) + 1) / d * nbMat G d j x y := rfl

example {d : ℕ} : NBStmt.{u} d = ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (j : ℕ) (v w : V), nbMat G d j v w = walkP σ j v w := rfl

end verbatim

end SCTransport
end CritFPTAS
