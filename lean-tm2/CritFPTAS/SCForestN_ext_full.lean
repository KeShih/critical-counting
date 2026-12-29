import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [EXT-FULL] `ext_full` (obligation `scforest`, deterministic leaf)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2), theorem `ext_full : ExtFullStmt d`; the
proposition `ExtFullStmt` and the maps `extToFull`, `fullToExt`, `asgOfFull` are in
`SCForestDefsNodes.lean`. Proved here as `CritFPTAS.SCForest.N.ext_full` (node-file convention,
report §11.2) and restated as `CritFPTAS.SCForest.ext_full_proof`, both with the verbatim type
`{d : ℕ} : ExtFullStmt d`. No `may_assume` hypothesis is used.

Source (forest.md line 3): "The depth `r(x)` of an exterior vertex is its distance to the nearest root
in `H`, hence `dist_G(x,P_t)=r(x)+1`"; §3: "where depths differ from the exterior convention by one";
§4: "Multiply the remaining sum by `d²` to change depth conventions".

## Proof

Write `vs = V(l)`, `H = G[S] − vs` (`extG`), `X = N(vs) ∖ vs` (`extRoots`).

* `ext_full_split`: a `G[S]`-walk from `x ∉ vs` to a vertex of `vs` contains, before its first `vs`
  vertex, an `H`-walk from `x` to a vertex of `X`, shorter by at least one (induction on the walk).
* (1) `ext_full_rooted_iff`: `H ≤ G[S]` and a root is adjacent to `vs` (forward); `ext_full_split`
  (backward).
* (2) `ext_full_depth_succ`: a shortest `H`-walk to `X` plus one edge to `vs` (`≤`);
  `ext_full_split` on a shortest `G[S]`-walk to `vs` (`≥`). The depth bookkeeping
  (`Nat.sInf_mem`, `Nat.sInf_le`) follows `SCForestCharge.exists_parent`.
* (3) `ext_full_toFull`, (4) `ext_full_toExt`, `ext_full_asg`: case split `x ∈ X`, `x ∈ vs`,
  otherwise. Spine vertices are isolated in `H` and not in `X`, so they are unrooted in `H`
  (`ext_full_not_rooted`); depth zero means membership for rooted vertices (`ext_full_mem_of_depth`).
* (5) `ext_full_chords`: a full-forest edge from a root goes into `vs` (`ext_full_par_root`), spine
  edges have their endpoints in `vs` (`ext_full_spine`), and the two forests agree off `X`.

Reused: `SimpleGraph.Reachable.mono`, `SimpleGraph.Walk.mapLe`, `Walk.length_mapLe`,
`Walk.concat`, `Walk.length_concat`, `Walk.eq_of_length_eq_zero`, `Adj.reachable`, `Nat.sInf_mem`,
`Nat.sInf_le`, `Sym2.ind`, `Sym2.mem_iff`, `List.IsInfix.subset` (Mathlib / core); the definitions
of `SCForestDefs` / `SCForestDefsNodes`; the proof pattern of `SCForestCharge.exists_parent`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset SimpleGraph

/-! ## Depth bookkeeping for a generic graph and root set -/

section gen

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- A walk to a root bounds the depth. -/
lemma ext_full_depth_le {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

/-- A rooted vertex has a walk to a root whose length is its depth. -/
lemma ext_full_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

/-- Roots have depth zero. -/
lemma ext_full_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (ext_full_depth_le H X hx Walk.nil)

/-- A rooted vertex of depth zero is a root. -/
lemma ext_full_mem_of_depth {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := ext_full_depth_spec H X hx
  rw [h0] at hp
  have hxi : x = i := Walk.eq_of_length_eq_zero hp
  subst hxi
  exact hi

/-- Roots are rooted. -/
lemma ext_full_rooted_of_mem {x : V} (hx : x ∈ X) : Rooted H X x := ⟨x, hx, Reachable.refl _⟩

/-- A neighbour of a rooted vertex is rooted. -/
lemma ext_full_rooted_of_adj {x y : V} (h : H.Adj x y) (hy : Rooted H X y) : Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

end gen

/-! ## The exterior graph of a vertex set -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
  (vs : Finset V)

lemma ext_full_adj {x y : V} : (extG P vs).Adj x y ↔ P.GS.Adj x y ∧ x ∉ vs ∧ y ∉ vs := Iff.rfl

lemma ext_full_le : extG P vs ≤ P.GS := fun _ _ h => h.1

lemma ext_full_memX {x : V} : x ∈ extRoots P vs ↔ x ∉ vs ∧ ∃ v ∈ vs, P.GS.Adj v x := by
  simp [extRoots]

lemma ext_full_notMem_vs {x : V} (hx : x ∈ extRoots P vs) : x ∉ vs :=
  ((ext_full_memX P vs).1 hx).1

/-- Spine vertices are unrooted in `H` (they are isolated in `H` and not in `X`). -/
lemma ext_full_not_rooted {x : V} (hx : x ∈ vs) : ¬ Rooted (extG P vs) (extRoots P vs) x := by
  rintro ⟨i, hi, ⟨p⟩⟩
  cases p with
  | nil => exact ext_full_notMem_vs P vs hi hx
  | cons h _ => exact ((ext_full_adj P vs).1 h).2.1 hx

/-- **The split at the first spine vertex.** A `G[S]`-walk from `x ∉ vs` into `vs` contains an
`H`-walk from `x` to a root, shorter by at least one. -/
lemma ext_full_split : ∀ {x v : V} (p : P.GS.Walk x v), x ∉ vs → v ∈ vs →
    ∃ i ∈ extRoots P vs, ∃ q : (extG P vs).Walk x i, q.length + 1 ≤ p.length := by
  intro x v p
  induction p with
  | nil => intro hx hv; exact absurd hv hx
  | @cons x y v hxy p ih =>
    intro hx hv
    by_cases hy : y ∈ vs
    · refine ⟨x, (ext_full_memX P vs).2 ⟨hx, y, hy, hxy.symm⟩, Walk.nil, ?_⟩
      simp only [Walk.length_cons, Walk.length_nil]
      omega
    · obtain ⟨i, hi, q, hq⟩ := ih hy hv
      refine ⟨i, hi, Walk.cons ((ext_full_adj P vs).2 ⟨hxy, hx, hy⟩) q, ?_⟩
      simp only [Walk.length_cons]
      omega

/-- **(1)** Rootedness off the spine: in `H` from `X` iff in `G[S]` from `vs`. -/
lemma ext_full_rooted_iff {x : V} (hx : x ∉ vs) :
    Rooted (extG P vs) (extRoots P vs) x ↔ Rooted P.GS vs x := by
  constructor
  · rintro ⟨i, hi, hr⟩
    obtain ⟨-, v, hv, hvi⟩ := (ext_full_memX P vs).1 hi
    exact ⟨v, hv, (hr.mono (ext_full_le P vs)).trans hvi.symm.reachable⟩
  · rintro ⟨v, hv, ⟨p⟩⟩
    obtain ⟨i, hi, q, -⟩ := ext_full_split P vs p hx hv
    exact ⟨i, hi, ⟨q⟩⟩

/-- **(2)** The full depth is the exterior depth plus one. -/
lemma ext_full_depth_succ {x : V} (hx : x ∉ vs) (hr : Rooted (extG P vs) (extRoots P vs) x) :
    depth P.GS vs x = depth (extG P vs) (extRoots P vs) x + 1 := by
  apply le_antisymm
  · obtain ⟨i, hi, q, hq⟩ := ext_full_depth_spec _ _ hr
    obtain ⟨-, v, hv, hvi⟩ := (ext_full_memX P vs).1 hi
    have h := ext_full_depth_le P.GS vs hv ((q.mapLe (ext_full_le P vs)).concat hvi.symm)
    rw [Walk.length_concat, Walk.length_mapLe, hq] at h
    exact h
  · obtain ⟨v, hv, p, hp⟩ := ext_full_depth_spec P.GS vs ((ext_full_rooted_iff P vs hx).1 hr)
    obtain ⟨i, hi, q, hq⟩ := ext_full_split P vs p hx hv
    have h := ext_full_depth_le _ _ hi q
    omega

/-- In a full breadth-first forest, the parent of a root of `X` is a spine vertex adjacent to it. -/
lemma ext_full_par_root {par : V → Option V} (hpar : IsBFSForest P.GS vs par) {i : V}
    (hi : i ∈ extRoots P vs) : ∃ y, par i = some y ∧ y ∈ vs ∧ P.GS.Adj y i := by
  obtain ⟨hiv, v, hv, hvi⟩ := (ext_full_memX P vs).1 hi
  have hr : Rooted P.GS vs i := ⟨v, hv, hvi.symm.reachable⟩
  obtain ⟨y, hy, hiy, hdep⟩ := (hpar i).1 ⟨hr, hiv⟩
  have h1 := ext_full_depth_le P.GS vs hv (Walk.cons hvi.symm Walk.nil)
  simp only [Walk.length_cons, Walk.length_nil] at h1
  have h0 : depth P.GS vs y = 0 := by omega
  have hry : Rooted P.GS vs y := ext_full_rooted_of_adj P.GS vs hiy.symm hr
  exact ⟨y, hy, ext_full_mem_of_depth P.GS vs hry h0, hiy.symm⟩

/-- **(3)** An exterior forest plus an assignment gives a full forest. -/
lemma ext_full_toFull {par : V → Option V} {asg : V → V}
    (hpar : IsBFSForest (extG P vs) (extRoots P vs) par)
    (hasg : IsAssignment P.GS vs (extRoots P vs) asg) :
    IsBFSForest P.GS vs (extToFull (extRoots P vs) par asg) := by
  intro x
  constructor
  · rintro ⟨hr, hxv⟩
    by_cases hxX : x ∈ extRoots P vs
    · obtain ⟨ha, hadj⟩ := hasg x hxX
      refine ⟨asg x, by simp only [extToFull, if_pos hxX], hadj.symm, ?_⟩
      rw [ext_full_depth_of_mem P.GS vs ha,
        ext_full_depth_succ P vs hxv (ext_full_rooted_of_mem _ _ hxX),
        ext_full_depth_of_mem _ _ hxX]
    · have hrH := (ext_full_rooted_iff P vs hxv).2 hr
      obtain ⟨y, hy, hxy, hdep⟩ := (hpar x).1 ⟨hrH, hxX⟩
      obtain ⟨hxyG, -, hyv⟩ := (ext_full_adj P vs).1 hxy
      have hrHy : Rooted (extG P vs) (extRoots P vs) y :=
        ext_full_rooted_of_adj _ _ hxy.symm hrH
      refine ⟨y, by simp only [extToFull, if_neg hxX]; exact hy, hxyG, ?_⟩
      have h1 := ext_full_depth_succ P vs hyv hrHy
      have h2 := ext_full_depth_succ P vs hxv hrH
      omega
  · intro h
    by_cases hxv : x ∈ vs
    · have hxX : x ∉ extRoots P vs := fun h' => ext_full_notMem_vs P vs h' hxv
      simp only [extToFull, if_neg hxX]
      exact (hpar x).2 (Or.inr (ext_full_not_rooted P vs hxv))
    · have hnr : ¬ Rooted P.GS vs x := h.resolve_left hxv
      have hnrH : ¬ Rooted (extG P vs) (extRoots P vs) x :=
        fun h' => hnr ((ext_full_rooted_iff P vs hxv).1 h')
      have hxX : x ∉ extRoots P vs := fun h' => hnrH (ext_full_rooted_of_mem _ _ h')
      simp only [extToFull, if_neg hxX]
      exact (hpar x).2 (Or.inr hnrH)

/-- **(4a)** A full forest gives an exterior forest (cut the root–pivot edges). -/
lemma ext_full_toExt {par : V → Option V} (hpar : IsBFSForest P.GS vs par) :
    IsBFSForest (extG P vs) (extRoots P vs) (fullToExt (extRoots P vs) par) := by
  intro x
  constructor
  · rintro ⟨hrH, hxX⟩
    have hxv : x ∉ vs := fun h => ext_full_not_rooted P vs h hrH
    have hr := (ext_full_rooted_iff P vs hxv).1 hrH
    obtain ⟨y, hy, hxy, hdep⟩ := (hpar x).1 ⟨hr, hxv⟩
    have h1 := ext_full_depth_succ P vs hxv hrH
    have hyv : y ∉ vs := by
      intro hyv
      have h0 := ext_full_depth_of_mem P.GS vs hyv
      exact hxX (ext_full_mem_of_depth _ _ hrH (by omega))
    have hxyH : (extG P vs).Adj x y := (ext_full_adj P vs).2 ⟨hxy, hxv, hyv⟩
    have hrHy := ext_full_rooted_of_adj _ _ hxyH.symm hrH
    refine ⟨y, by simp only [fullToExt, if_neg hxX]; exact hy, hxyH, ?_⟩
    have h2 := ext_full_depth_succ P vs hyv hrHy
    omega
  · intro h
    by_cases hxX : x ∈ extRoots P vs
    · simp only [fullToExt, if_pos hxX]
    · simp only [fullToExt, if_neg hxX]
      have hnrH := h.resolve_left hxX
      by_cases hxv : x ∈ vs
      · exact (hpar x).2 (Or.inl hxv)
      · exact (hpar x).2 (Or.inr fun h' => hnrH ((ext_full_rooted_iff P vs hxv).2 h'))

/-- **(4b)** A full forest gives an assignment (each root to its parent pivot). -/
lemma ext_full_asg {par : V → Option V} (hpar : IsBFSForest P.GS vs par) :
    IsAssignment P.GS vs (extRoots P vs) (asgOfFull par) := by
  intro i hi
  obtain ⟨y, hy, hyv, hyi⟩ := ext_full_par_root P vs hpar hi
  simp only [asgOfFull, hy, Option.getD_some]
  exact ⟨hyv, hyi⟩

/-- Edges of `H` are the edges of `G[S]` off the spine. -/
lemma ext_full_edgeSet (e : Sym2 V) :
    e ∈ (extG P vs).edgeSet ↔ e ∈ P.GS.edgeSet ∧ ∀ x ∈ e, x ∉ vs := by
  induction e using Sym2.ind with
  | mk a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, ext_full_adj]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]

end ext

section chords

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- A spine edge has an endpoint on the spine. -/
lemma ext_full_spine {l : List V} {e : Sym2 V} (h : IsSpineEdge l e) : ∃ x ∈ e, x ∈ l.toFinset := by
  obtain ⟨a, b, rfl, hab⟩ := h
  exact ⟨a, Sym2.mem_mk_left a b, List.mem_toFinset.2 (hab.subset (by simp))⟩

/-- **(5)** For a full forest and an exterior forest that agree off `X`, the exterior chords are the
full chords with both endpoints off the spine. -/
lemma ext_full_chords (l : List V) {parF parE : V → Option V}
    (hF : IsBFSForest P.GS l.toFinset parF)
    (hE : IsBFSForest (extG P l.toFinset) (extRoots P l.toFinset) parE)
    (hag : ∀ x, x ∉ extRoots P l.toFinset → parF x = parE x) (e : Sym2 V) :
    e ∈ chords (extG P l.toFinset) (extRoots P l.toFinset) parE ↔
      (e ∈ fullChords P.GS l parF ∧ ∀ x ∈ e, x ∉ l.toFinset) := by
  simp only [chords, fullChords, Finset.mem_filter, Finset.mem_univ, true_and, IsChord]
  rw [ext_full_edgeSet]
  constructor
  · rintro ⟨⟨heG, hoff⟩, hroot, hnf⟩
    refine ⟨⟨⟨heG, fun x hx => (ext_full_rooted_iff P _ (hoff x hx)).1 (hroot x hx), ?_⟩, ?_⟩,
      hoff⟩
    · rintro ⟨x, y, rfl, hxy⟩
      by_cases hxX : x ∈ extRoots P l.toFinset
      · obtain ⟨y', hy', hy'v, -⟩ := ext_full_par_root P _ hF hxX
        rw [hxy] at hy'
        have hyy : y = y' := Option.some.inj hy'
        subst hyy
        exact hoff _ (Sym2.mem_mk_right _ _) hy'v
      · exact hnf ⟨x, y, rfl, by rw [← hag x hxX]; exact hxy⟩
    · intro hsp
      obtain ⟨x, hx, hxl⟩ := ext_full_spine hsp
      exact hoff x hx hxl
  · rintro ⟨⟨⟨heG, hroot, hnf⟩, -⟩, hoff⟩
    refine ⟨⟨heG, hoff⟩, fun x hx => (ext_full_rooted_iff P _ (hoff x hx)).2 (hroot x hx), ?_⟩
    rintro ⟨x, y, rfl, hxy⟩
    by_cases hxX : x ∈ extRoots P l.toFinset
    · rw [(hE x).2 (Or.inl hxX)] at hxy
      exact (Option.some_ne_none y hxy.symm).elim
    · exact hnf ⟨x, y, rfl, by rw [hag x hxX]; exact hxy⟩

end chords

/-- **[EXT-FULL] The exterior/full dictionary** (forest.md line 3: "The depth `r(x)` of an exterior
vertex is its distance to the nearest root in `H`, hence `dist_G(x,P_t)=r(x)+1`"; §3: "where depths
differ from the exterior convention by one"; §4: "Multiply the remaining sum by `d²` to change depth
conventions"). Frozen statement `SCForestNodes.lean` `ext_full` (v2), verbatim type. -/
theorem ext_full {d : ℕ} : ExtFullStmt d := by
  intro V _ _ P l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ext_full_rooted_iff P l.toFinset hx
  · intro x hx hr
    exact ext_full_depth_succ P l.toFinset hx hr
  · intro par asg hpar hasg
    exact ext_full_toFull P l.toFinset hpar hasg
  · intro par hpar
    exact ⟨ext_full_toExt P l.toFinset hpar, ext_full_asg P l.toFinset hpar⟩
  · intro parF parE hF hE hag e
    exact ext_full_chords P l hF hE hag e

end N

/-- **[EXT-FULL]** restated under the name of the task (`ext_full_proof`, like `condE_path_proof`
and `rev_charge_proof`), verbatim frozen type. -/
theorem ext_full_proof {d : ℕ} : ExtFullStmt d := N.ext_full

end SCForest
end CritFPTAS
