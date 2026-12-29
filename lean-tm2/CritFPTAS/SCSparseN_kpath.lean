import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCForestForeDefs

/-!
# SPARSE-CORE node [K-PATH] `kpath` (PROVED)

Frozen statement: `KPathStmt d` (`SCSparseDefsPlan.lean:50`, module sha256
`13e6d2bb54970722ceb27bcf91ab2a0ea71c94765e7bccc487fd4b7dc033d24b`); template theorem
`CritFPTAS.SCSparse.kpath` (`SCSparseSubNodes.lean:22`). `may_assume`: none. Source (sparse.md:72):
"A directed chord in (S1) gives a simple exterior path of length `2r+O(1)` between roots at weight
within a constant factor of the indicated one. The path identifies the chord since it contains just
one."

**Proof.** Constant `C = (d²p₀(1−p₀))^{−1}` (`p₀ = 1/(d+1)`), the prefactor of `KMat`, fixed from `d`.
1. (`kpath_arm_exists`, `kpath_arm`) A rooted `x` of depth `k` has an `H`-walk to `treeRoot x` whose
   vertex list is the forest arm `fdArm par k x` (induction on `k`, one parent step at a time).
2. (`kpath_walk`) For a chord `xy` the walk `treeRoot x ⇝ x → y ⇝ treeRoot y` (reversed arm of `x`, the
   chord, the arm of `y`) has vertex list the ear `fdEar H X par x y []`, length `r(x)+r(y)+1`, and is
   a path when the two tree roots differ (each arm is nodup; the trees are disjoint).
3. (`kpath_sum_le`) The map chord `↦` path is injective (`fd_ear_inj`: the vertex list determines
   `x, y`), so `Σ_T d^{−(r(x)+r(y)+1)} ≤ G^H_{≤h}(i,j)` for every set `T` of directed chords from the
   tree of `i` to the tree of `j` whose lengths are `≤ h` (`Finset.sum_image`,
   `Finset.sum_le_sum_of_subset_of_nonneg`), hence `≤ G^H(i,j)`.
4. `K^{(≥m)} − K^{(≥m+1)}` is the sum over the chords of edge depth exactly `m`
   (`Finset.sum_sdiff_eq_sub`); for them `|r(x) − r(y)| ≤ 1` (`fd_depth_adj_le`) gives
   `r(x)+r(y)+1 ≤ 2m+2`.

Reused (root, `SCForestForeDefs`): `SCForest.N.fdArm`, `fd_arm_spec`, `fdEar`, `fd_ear_inj`,
`fd_ear_length`, `fd_treeRoot_step`, `fd_depth_mem`, `fd_rooted_of_adj`, `fd_depth_adj_le`;
(`SCGreenDefs`) `SCGreen.greenLe`, `SCGreen.greenLe_le_greenFn`; (`WalksDefs`) `Walks.greenFn`;
Mathlib `SimpleGraph.Walk.support_append`, `support_reverse`, `support_cons`, `support_copy`,
`length_support`, `length_copy`, `isPath_def`, `isPath_copy`, `SimpleGraph.mem_edgeSet`,
`List.nodup_append`, `Finset.sum_attach`, `Finset.sum_image`, `Finset.sum_sdiff_eq_sub`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.le_sup`. Helpers are prefixed `kpath_` (namespace `SCSparse.N`). Main theorems:
`CritFPTAS.SCSparse.kpath_proof` (task name) and `CritFPTAS.SCSparse.N.kpath` (§12.2 convention), both of type `KPathStmt d` from `2 ≤ d`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCForest.N Walks SCGreen

namespace N

section kpath_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- A rooted vertex of depth `k` has an `H`-walk to its tree root whose vertex list is its arm. -/
lemma kpath_arm_exists (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (x : V), Rooted H X x → depth H X x = k →
      ∃ p : H.Walk x (treeRoot H X par x), p.support = fdArm par k x
  | 0, x, _, h0 => by
    have htr : treeRoot H X par x = x := by simp [treeRoot, h0]
    rw [htr]
    exact ⟨Walk.nil, rfl⟩
  | k + 1, x, hx, hk => by
    have hxX : x ∉ X := fun h => by rw [fd_depth_mem h] at hk; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hpr : Rooted H X p := fd_rooted_of_adj hx hadj.symm
    have hpk : depth H X p = k := by omega
    have htr := fd_treeRoot_step hp hdep
    obtain ⟨q, hq⟩ := kpath_arm_exists hpar k p hpr hpk
    have harm : fdArm par (k + 1) x = x :: fdArm par k p := by simp [fdArm, hp]
    rw [htr]
    exact ⟨Walk.cons hadj q, by rw [Walk.support_cons, hq, harm]⟩

/-- The arm of a rooted vertex, as an `H`-walk to its tree root. -/
def kpath_arm (hpar : IsBFSForest H X par) (x : V) (hx : Rooted H X x) :
    H.Walk x (treeRoot H X par x) :=
  Classical.choose (kpath_arm_exists hpar (depth H X x) x hx rfl)

lemma kpath_arm_support (hpar : IsBFSForest H X par) (x : V) (hx : Rooted H X x) :
    (kpath_arm hpar x hx).support = fdArm par (depth H X x) x :=
  Classical.choose_spec (kpath_arm_exists hpar (depth H X x) x hx rfl)

/-- The walk `treeRoot x ⇝ x → y ⇝ treeRoot y` of a chord `xy`. -/
def kpath_walk (hpar : IsBFSForest H X par) {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x)
    (hy : Rooted H X y) : H.Walk (treeRoot H X par x) (treeRoot H X par y) :=
  (kpath_arm hpar x hx).reverse.append (Walk.cons hxy (kpath_arm hpar y hy))

lemma kpath_walk_support (hpar : IsBFSForest H X par) {x y : V} (hxy : H.Adj x y)
    (hx : Rooted H X x) (hy : Rooted H X y) :
    (kpath_walk hpar hxy hx hy).support = fdEar H X par x y [] := by
  simp only [kpath_walk, Walk.support_append, Walk.support_reverse, Walk.support_cons,
    List.tail_cons, kpath_arm_support, fdEar, List.append_nil]

lemma kpath_walk_length (hpar : IsBFSForest H X par) {x y : V} (hxy : H.Adj x y)
    (hx : Rooted H X x) (hy : Rooted H X y) :
    (kpath_walk hpar hxy hx hy).length = depth H X x + depth H X y + 1 := by
  have h1 := (kpath_walk hpar hxy hx hy).length_support
  rw [kpath_walk_support, fd_ear_length] at h1
  simp only [List.length_nil] at h1
  omega

lemma kpath_walk_isPath (hpar : IsBFSForest H X par) {x y : V} (hxy : H.Adj x y)
    (hx : Rooted H X x) (hy : Rooted H X y) (hne : treeRoot H X par x ≠ treeRoot H X par y) :
    (kpath_walk hpar hxy hx hy).IsPath := by
  rw [Walk.isPath_def, kpath_walk_support]
  obtain ⟨-, -, nx, -, -, mx⟩ := fd_arm_spec hpar _ x hx rfl
  obtain ⟨-, -, ny, -, -, my⟩ := fd_arm_spec hpar _ y hy rfl
  simp only [fdEar, List.append_nil]
  rw [List.nodup_append]
  refine ⟨List.nodup_reverse.2 nx, ny, ?_⟩
  intro a ha b hb hab
  subst hab
  rw [List.mem_reverse] at ha
  exact hne (((mx a ha).2.1).symm.trans ((my a hb).2.1))

lemma kpath_chord_adj {x y : V} (h : s(x, y) ∈ chords H X par) : H.Adj x y := by
  simp only [chords, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact (SimpleGraph.mem_edgeSet H).1 h.1

lemma kpath_chord_rooted {x y : V} (h : s(x, y) ∈ chords H X par) :
    Rooted H X x ∧ Rooted H X y := by
  simp only [chords, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact ⟨h.2.1 x (Sym2.mem_mk_left _ _), h.2.1 y (Sym2.mem_mk_right _ _)⟩

/-- **The injection into simple paths.** For a set `T` of chords directed from the tree of `i` to
the tree of `j ≠ i`, all with `r(x)+r(y)+1 ≤ h`: `Σ_T d^{−(r(x)+r(y)+1)} ≤ G^H_{≤h}(i,j)`. -/
lemma kpath_sum_le (hpar : IsBFSForest H X par) [DecidableRel H.Adj] (d : ℕ) {i j : V}
    (hij : i ≠ j) (T : Finset (V × V))
    (hT : ∀ xy ∈ T, s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 = i ∧
      treeRoot H X par xy.2 = j)
    (h : ℕ) (hh : ∀ xy ∈ T, depth H X xy.1 + depth H X xy.2 + 1 ≤ h) :
    ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1) ≤ greenLe H d h i j := by
  classical
  have hrt : ∀ a : T, Rooted H X a.1.1 ∧ Rooted H X a.1.2 := fun a =>
    kpath_chord_rooted (hT a.1 a.2).1
  have hne : ∀ a : T, treeRoot H X par a.1.1 ≠ treeRoot H X par a.1.2 := fun a => by
    rw [(hT a.1 a.2).2.1, (hT a.1 a.2).2.2]; exact hij
  let f : T → H.Path i j := fun a =>
    ⟨(kpath_walk hpar (kpath_chord_adj (hT a.1 a.2).1) (hrt a).1 (hrt a).2).copy
        (hT a.1 a.2).2.1 (hT a.1 a.2).2.2,
      (Walk.isPath_copy _ _ _).2 (kpath_walk_isPath hpar _ _ _ (hne a))⟩
  have hf_len : ∀ a : T, (f a).1.length = depth H X a.1.1 + depth H X a.1.2 + 1 := fun a => by
    simp only [f, Walk.length_copy, kpath_walk_length]
  have hf_inj : Set.InjOn f (T.attach : Set T) := by
    intro a _ b _ hab
    have h1 : (f a).1.support = (f b).1.support := by rw [hab]
    simp only [f, Walk.support_copy, kpath_walk_support] at h1
    obtain ⟨e1, e2⟩ := fd_ear_inj hpar (hrt a).1 (hrt a).2 (hrt b).1 (hrt b).2 (hne a) (hne b) h1
    exact Subtype.ext (Prod.ext e1 e2)
  rw [← Finset.sum_attach T]
  calc ∑ a ∈ T.attach, ((d : ℝ)⁻¹) ^ (depth H X a.1.1 + depth H X a.1.2 + 1)
      = ∑ a ∈ T.attach, ((d : ℝ)⁻¹) ^ (f a).1.length :=
        sum_congr rfl fun a _ => by rw [hf_len]
    _ = ∑ p ∈ T.attach.image f, ((d : ℝ)⁻¹) ^ p.1.length := (Finset.sum_image (f := fun p : H.Path i j => ((d : ℝ)⁻¹) ^ p.1.length) hf_inj).symm
    _ ≤ greenLe H d h i j := by
        unfold greenLe
        refine sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
        intro p hp
        obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        simp only [mem_filter, mem_univ, true_and]
        rw [hf_len]
        exact hh a.1 a.2

/-- The same sum is at most `G^H(i,j)`. -/
lemma kpath_sum_le_greenFn (hpar : IsBFSForest H X par) [DecidableRel H.Adj] (d : ℕ) {i j : V}
    (hij : i ≠ j) (T : Finset (V × V))
    (hT : ∀ xy ∈ T, s(xy.1, xy.2) ∈ chords H X par ∧ treeRoot H X par xy.1 = i ∧
      treeRoot H X par xy.2 = j) :
    ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1) ≤ greenFn H d i j :=
  (kpath_sum_le hpar d hij T hT (T.sup fun xy => depth H X xy.1 + depth H X xy.2 + 1)
    fun _xy hxy => Finset.le_sup (f := fun xy : V × V => depth H X xy.1 + depth H X xy.2 + 1)
      hxy).trans (greenLe_le_greenFn H d _ i j)

end kpath_helpers

end N

/-- **[K-PATH]** (sparse.md:72): "A directed chord in (S1) gives a simple exterior path of length
`2r+O(1)` between roots at weight within a constant factor of the indicated one. The path identifies
the chord since it contains just one." -/
theorem kpath_proof {d : ℕ} (hd : 2 ≤ d) : KPathStmt d := by
  have hC0 : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
    have h1 : (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    exact inv_nonneg.2 (mul_nonneg (by positivity) (by linarith))
  refine ⟨_, hC0, ?_⟩
  intro V _ _ H _ X par hpar i j hij
  refine ⟨?_, fun m => ?_⟩
  · unfold KMat
    rw [if_neg hij]
    refine mul_le_mul_of_nonneg_left (N.kpath_sum_le_greenFn hpar d hij _ ?_) hC0
    intro xy hxy
    obtain ⟨h1, h2, h3, -⟩ := (mem_filter.1 hxy).2
    exact ⟨h1, h2, h3⟩
  · unfold KMat
    rw [if_neg hij, if_neg hij, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    refine le_trans (le_of_eq (Finset.sum_sdiff_eq_sub ?_).symm) ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      exact ⟨hxy.1, hxy.2.1, hxy.2.2.1, by omega⟩
    · refine N.kpath_sum_le hpar d hij _ ?_ (2 * m + 2) ?_
      · intro xy hxy
        obtain ⟨h1, h2, h3, -⟩ := (mem_filter.1 (mem_sdiff.1 hxy).1).2
        exact ⟨h1, h2, h3⟩
      · intro xy hxy
        obtain ⟨hin, hout⟩ := mem_sdiff.1 hxy
        obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hin).2
        have h5 : ¬ (m + 1 ≤ edgeDepth H X s(xy.1, xy.2)) := fun h5 =>
          hout (mem_filter.2 ⟨mem_univ _, h1, h2, h3, h5⟩)
        have hadj := N.kpath_chord_adj h1
        obtain ⟨hx, hy⟩ := N.kpath_chord_rooted h1
        have hyx : depth H X xy.2 ≤ depth H X xy.1 + 1 := fd_depth_adj_le hx hadj.symm
        have hxy' : depth H X xy.1 ≤ depth H X xy.2 + 1 := fd_depth_adj_le hy hadj
        simp only [edgeDepth, Sym2.lift_mk] at h4 h5
        rw [Nat.min_def] at h4 h5
        split_ifs at h4 h5 <;> omega

namespace N

/-- The node theorem under the plan's name (`PlanSigs.lean:16`, verbatim signature): the same theorem
as `kpath_proof`. -/
theorem kpath {d : ℕ} (hd : 2 ≤ d) : KPathStmt d :=
  kpath_proof hd

end N
end SCSparse
end CritFPTAS
