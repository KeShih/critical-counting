import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCForestCoreBase

/-!
# SPARSE-CORE node [K-FAR] `kfar` (PROVED)

`KFarStmt` (frozen, `SCSparseDefsNodes.lean`): if every walk from a test root to a chord endpoint has
length `≥ m`, the chords counted by `K_ij` (`i, j` test roots) have edge depth `≥ m`, so
`K⁰_ij = K^{(≥m)}_ij`. Proof: following parents from a rooted vertex `x` for `r(x)` steps is a walk of
length `r(x)` to `treeRoot x` (`walk_to_treeRoot`, induction on the depth); reversed, it is a walk from
the root, so `ChordFar` gives `m ≤ r(x)`, and `r_{xy} = min(r(x), r(y))`.
Reused (root, `SCForestCoreBase`): `SCForest.N.core_of_f10_aux.depth_of_mem`, `mem_of_depth_zero`,
`rooted_of_adj` (pattern of `SCForestCharge.exists_parent`).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCForest.N.core_of_f10_aux

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- Following parents from a rooted vertex of depth `n` is a walk of length `n` to its tree root. -/
theorem walk_to_treeRoot (hpar : IsBFSForest H X par) :
    ∀ (n : ℕ) (x : V), Rooted H X x → depth H X x = n →
      ∃ p : H.Walk x (treeRoot H X par x), p.length = n := by
  intro n
  induction n with
  | zero =>
    intro x hx h0
    have hxX : x ∈ X := mem_of_depth_zero hx h0
    have ht : treeRoot H X par x = x := by
      unfold treeRoot; rw [h0]; rfl
    rw [ht]
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro x hx hn
    have hxX : x ∉ X := fun h => by rw [depth_of_mem h] at hn; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hdyn : depth H X y = n := by omega
    have hyr : Rooted H X y := by
      obtain ⟨i, hi, hr⟩ := hx
      exact ⟨i, hi, hadj.symm.reachable.trans hr⟩
    have ht : treeRoot H X par x = treeRoot H X par y := by
      unfold treeRoot
      rw [hn, hdyn, Function.iterate_succ_apply, hy]
      rfl
    obtain ⟨p, hp⟩ := ih y hyr hdyn
    rw [ht]
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

end

/-- **[K-FAR]** (chain.md:25). -/
theorem kfar_proof {d : ℕ} : KFarStmt d := by
  intro V _ _ H X par hpar Y' _ m hm i hi j hj
  classical
  unfold KMat
  split_ifs with hij
  · rfl
  · congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext xy
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hch, hxi, hyj, -⟩
      refine ⟨hch, hxi, hyj, ?_⟩
      have hIs : IsChord H X par s(xy.1, xy.2) := by
        unfold chords at hch; exact (mem_filter.1 hch).2
      have hx : Rooted H X xy.1 := hIs.2.1 xy.1 (Sym2.mem_mk_left _ _)
      have hy : Rooted H X xy.2 := hIs.2.1 xy.2 (Sym2.mem_mk_right _ _)
      obtain ⟨px, hpx⟩ := walk_to_treeRoot hpar _ xy.1 hx rfl
      obtain ⟨py, hpy⟩ := walk_to_treeRoot hpar _ xy.2 hy rfl
      have h1 : m ≤ depth H X xy.1 := by
        have := hm i hi _ hch xy.1 (Sym2.mem_mk_left _ _) (px.copy rfl hxi).reverse
        rwa [Walk.length_reverse, Walk.length_copy, hpx] at this
      have h2 : m ≤ depth H X xy.2 := by
        have := hm j hj _ hch xy.2 (Sym2.mem_mk_right _ _) (py.copy rfl hyj).reverse
        rwa [Walk.length_reverse, Walk.length_copy, hpy] at this
      simp only [edgeDepth, Sym2.lift_mk]
      exact le_min h1 h2
    · rintro ⟨hch, hxi, hyj, -⟩
      exact ⟨hch, hxi, hyj, Nat.zero_le _⟩

end SCSparse
end CritFPTAS
