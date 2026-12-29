import CritFPTAS.SCForestForeWalk

/-!
# SC-FOREST node [FD-CONN] `fore_conn` (obligation `scforest`, round 2)

Frozen statement: `ForeConnStmt` (`SCForestForeWalk.lean:61`, with `FdConn` at l. 46); template
`theorem fore_conn : ForeConnStmt` (`SCForestSubNodes.lean:50`); node signature
`theorem N.fore_conn : ForeConnStmt` (`PlanSigs2.lean`). `may_assume`: none. `fore_conn_proof` is the
same theorem under the name requested by the round-2 task.

Source (forest.md §2.1 ¶2): "Fix a chord counted in `W_h` and choose another one `f` at minimum
distance among the other chords. A shortest connector from `e` to `f` uses only forest edges … Let
`w` be the closest common ancestor".

## Proof (generic breadth-first forest, deterministic)

Write `up z = (par z).getD z` and `anc v k = up^[r v - k] v` (the ancestor of `v` at depth `k`).

* **Invariant** `fore_conn_inv x z m`: there is a depth `δ ≤ r x, r z` with
  `anc x δ = anc z δ` and tree distance `(r x - δ) + (r z - δ) ≤ m`.
  - reflexive at `m = 0` (`fore_conn_inv_refl`, `δ = r x`);
  - a forest step `z → w` (`par z = some w` or `par w = some z`, so the depth changes by exactly
    one, `fore_conn_par`) turns `inv x z m` into `inv x w (m + 1)` (`fore_conn_inv_up`,
    `fore_conn_inv_down`).
* **Scan** (`fore_conn_scan`, by induction on the crowding walk `W : a → b`, `a ∈ e`, `b ∈ f₀`): carry
  the last visited endpoint `x̃ ∈ e` of `e` and the invariant from `x̃` to the current vertex. At a step
  `z → w`: if `w ∈ e`, restart at `x̃ = w`; else if the step is a forest edge, extend the invariant;
  else `s(z, w)` is a chord (its endpoints are rooted and it is not a forest edge) and `s(z, w) ≠ e`
  (because `w ∉ e`): stop with `f = s(z, w)`, `ỹ = z`. If the walk ends without stopping, `f = f₀`
  with `ỹ = b`. The invariant length is at most `|W| ≤ h`.
* **Lowest common ancestor** (`fore_conn_lca`): replace `δ` by the largest `k ≤ min (r x̃) (r ỹ)` with
  `anc x̃ k = anc ỹ k` (`Nat.findGreatest`); maximality gives the distinct-children clause and the
  tree distance only decreases.

This is the hint's cut "after the last visit to an endpoint of `e`, then at the first non-forest
edge", done in one pass, with the invariant replacing the explicit forest-edge sub-walk and its
minimum-depth vertex.

Reuse: `fd_rooted_of_adj` (`SCForestForeDefs`); Mathlib `Nat.findGreatest`, `Nat.findGreatest_spec`,
`Nat.le_findGreatest`, `Nat.findGreatest_le`, `Nat.findGreatest_is_greatest`,
`Function.iterate_succ_apply`, `Function.iterate_succ_apply'`, `Sym2.eq_iff`, `Sym2.mem_iff_exists`,
`Sym2.mem_mk_left`, `Sym2.mem_mk_right`, `Sym2.mem_iff`, `SimpleGraph.mem_edgeSet`,
`SimpleGraph.Walk.length_cons`.

No hypotheses beyond the frozen statement; no open holes.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset SimpleGraph

section foreConn

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- The invariant of the scan: a common ancestor of `x` and `z` at depth `δ`, with tree distance
`(r x - δ) + (r z - δ) ≤ m`. -/
def fore_conn_inv (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x z : V) (m : ℕ) :
    Prop :=
  ∃ δ : ℕ, δ ≤ depth H X x ∧ δ ≤ depth H X z ∧ depth H X x - δ + (depth H X z - δ) ≤ m ∧
    (fun v => (par v).getD v)^[depth H X x - δ] x = (fun v => (par v).getD v)^[depth H X z - δ] z

/-- A parent step of a breadth-first forest is an edge one level up. -/
lemma fore_conn_par (hpar : IsBFSForest H X par) {z w : V} (h : par z = some w) :
    H.Adj z w ∧ depth H X w + 1 = depth H X z := by
  have hz : Rooted H X z ∧ z ∉ X := by
    by_contra hc
    have hc' : z ∈ X ∨ ¬ Rooted H X z := by tauto
    rw [(hpar z).2 hc'] at h
    simp at h
  obtain ⟨y, hy, hadj, hd⟩ := (hpar z).1 hz
  rw [h] at hy
  cases Option.some.inj hy
  exact ⟨hadj, hd⟩

lemma fore_conn_inv_refl (x : V) : fore_conn_inv H X par x x 0 :=
  ⟨depth H X x, le_rfl, le_rfl, by simp, rfl⟩

lemma fore_conn_inv_mono {x z : V} {m m' : ℕ} (h : fore_conn_inv H X par x z m) (hm : m ≤ m') :
    fore_conn_inv H X par x z m' := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := h
  exact ⟨δ, h1, h2, h3.trans hm, h4⟩

/-- A step up (`par z = some w`) preserves the invariant at the cost of one. -/
lemma fore_conn_inv_up (hpar : IsBFSForest H X par) {x z w : V} {m : ℕ}
    (hzw : par z = some w) (h : fore_conn_inv H X par x z m) : fore_conn_inv H X par x w (m + 1) := by
  obtain ⟨-, hd⟩ := fore_conn_par hpar hzw
  have hup : (par z).getD z = w := by simp [hzw]
  obtain ⟨δ, h1, h2, h3, h4⟩ := h
  by_cases hδ : δ ≤ depth H X w
  · refine ⟨δ, h1, hδ, by omega, ?_⟩
    rw [h4, show depth H X z - δ = (depth H X w - δ) + 1 by omega, Function.iterate_succ_apply,
      hup]
  · have hδz : δ = depth H X z := by omega
    refine ⟨depth H X w, by omega, le_rfl, by omega, ?_⟩
    rw [show depth H X x - depth H X w = (depth H X x - δ) + 1 by omega,
      Function.iterate_succ_apply', h4, show depth H X z - δ = 0 by omega]
    simpa using hup

/-- A step down (`par w = some z`) preserves the invariant at the cost of one. -/
lemma fore_conn_inv_down (hpar : IsBFSForest H X par) {x z w : V} {m : ℕ}
    (hwz : par w = some z) (h : fore_conn_inv H X par x z m) :
    fore_conn_inv H X par x w (m + 1) := by
  obtain ⟨-, hd⟩ := fore_conn_par hpar hwz
  have hup : (par w).getD w = z := by simp [hwz]
  obtain ⟨δ, h1, h2, h3, h4⟩ := h
  refine ⟨δ, h1, by omega, by omega, ?_⟩
  rw [h4, show depth H X w - δ = (depth H X z - δ) + 1 by omega, Function.iterate_succ_apply, hup]

/-- Membership in `chords`, unfolded. -/
lemma fore_conn_mem_chords {f : Sym2 V} :
    f ∈ chords H X par ↔ f ∈ H.edgeSet ∧ (∀ x ∈ f, Rooted H X x) ∧ ¬ IsForestEdge par f := by
  classical
  unfold chords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- **The scan.** Along an `H`-walk `p : z → b` ending at an endpoint `b` of a chord `f₀ ≠ e`, from a
state (last visited endpoint `xt ∈ e`, invariant from `xt` to the rooted current vertex `z` with
length `m`), there is an endpoint `xt' ∈ e`, a chord `s(yt, yt') ≠ e` and the invariant from `xt'`
to `yt` with length `m + |p|`. -/
lemma fore_conn_scan (hpar : IsBFSForest H X par) {e f₀ : Sym2 V} (hf₀ : f₀ ∈ chords H X par)
    (hf₀e : f₀ ≠ e) {z b : V} (p : H.Walk z b) (hb : b ∈ f₀) :
    ∀ (xt : V) (m : ℕ), xt ∈ e → Rooted H X z → fore_conn_inv H X par xt z m →
      ∃ xt' yt yt' : V, xt' ∈ e ∧ s(yt, yt') ∈ chords H X par ∧ s(yt, yt') ≠ e ∧
        fore_conn_inv H X par xt' yt (m + p.length) := by
  induction p with
  | nil =>
    intro xt m hx _ hinv
    obtain ⟨b', rfl⟩ := Sym2.mem_iff_exists.1 hb
    exact ⟨xt, _, b', hx, hf₀, hf₀e, by simpa using hinv⟩
  | @cons u w v hadj p' ih =>
    intro xt m hx hz hinv
    have hw : Rooted H X w := fd_rooted_of_adj hz hadj.symm
    by_cases hwe : w ∈ e
    · obtain ⟨xt', yt, yt', h1, h2, h3, h4⟩ := ih hb w 0 hwe hw (fore_conn_inv_refl w)
      exact ⟨xt', yt, yt', h1, h2, h3,
        fore_conn_inv_mono h4 (by simp only [Walk.length_cons]; omega)⟩
    by_cases hup : par u = some w
    · obtain ⟨xt', yt, yt', h1, h2, h3, h4⟩ := ih hb xt (m + 1) hx hw
        (fore_conn_inv_up hpar hup hinv)
      exact ⟨xt', yt, yt', h1, h2, h3,
        fore_conn_inv_mono h4 (by simp only [Walk.length_cons]; omega)⟩
    by_cases hdn : par w = some u
    · obtain ⟨xt', yt, yt', h1, h2, h3, h4⟩ := ih hb xt (m + 1) hx hw
        (fore_conn_inv_down hpar hdn hinv)
      exact ⟨xt', yt, yt', h1, h2, h3,
        fore_conn_inv_mono h4 (by simp only [Walk.length_cons]; omega)⟩
    -- the first non-forest edge after the last visit to `e`: a chord different from `e`
    refine ⟨xt, u, w, hx, ?_, ?_, fore_conn_inv_mono hinv (by omega)⟩
    · refine fore_conn_mem_chords.2 ⟨(SimpleGraph.mem_edgeSet H).2 hadj, ?_, ?_⟩
      · intro x hxm
        rcases Sym2.mem_iff.1 hxm with rfl | rfl
        · exact hz
        · exact hw
      · rintro ⟨x, y, hxy, hp⟩
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hup hp
        · exact hdn hp
    · intro hfe
      exact hwe (hfe ▸ Sym2.mem_mk_right u w)

/-- **The lowest common ancestor.** From the invariant with length `≤ h`, the largest common-ancestor
depth `δ` gives the connector clauses of `FdConn`. -/
lemma fore_conn_lca {x y : V} {n h : ℕ} (hinv : fore_conn_inv H X par x y n) (hn : n ≤ h) :
    ∃ δ : ℕ, δ ≤ depth H X x ∧ δ ≤ depth H X y ∧
      depth H X x - δ + (depth H X y - δ) ≤ h ∧
      (fun z => (par z).getD z)^[depth H X x - δ] x =
        (fun z => (par z).getD z)^[depth H X y - δ] y ∧
      (δ < depth H X x → δ < depth H X y →
        (fun z => (par z).getD z)^[depth H X x - δ - 1] x ≠
          (fun z => (par z).getD z)^[depth H X y - δ - 1] y) := by
  obtain ⟨δ₀, h1, h2, h3, h4⟩ := hinv
  set P : ℕ → Prop := fun k => (fun z => (par z).getD z)^[depth H X x - k] x =
    (fun z => (par z).getD z)^[depth H X y - k] y with hP
  set N := min (depth H X x) (depth H X y) with hN
  have hδ₀N : δ₀ ≤ N := le_min h1 h2
  have hPδ₀ : P δ₀ := h4
  refine ⟨Nat.findGreatest P N, ?_, ?_, ?_, Nat.findGreatest_spec hδ₀N hPδ₀, ?_⟩
  · exact (Nat.findGreatest_le N).trans (min_le_left _ _)
  · exact (Nat.findGreatest_le N).trans (min_le_right _ _)
  · have := Nat.le_findGreatest hδ₀N hPδ₀
    omega
  · intro hx hy hEq
    have hle : Nat.findGreatest P N + 1 ≤ N := by
      rw [hN]; exact le_min hx hy
    refine Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ?_
    show (fun z => (par z).getD z)^[depth H X x - (Nat.findGreatest P N + 1)] x =
      (fun z => (par z).getD z)^[depth H X y - (Nat.findGreatest P N + 1)] y
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    exact hEq

end foreConn

/-- **[FD-CONN]** Every chord crowded at scale `h` of a breadth-first forest has a connector
(generic graph `H`, root set `X`). forest.md §2.1 ¶2: "Fix a chord counted in `W_h` and choose
another one `f` at minimum distance among the other chords. A shortest connector from `e` to `f`
uses only forest edges … Let `w` be the closest common ancestor". -/
theorem fore_conn : ForeConnStmt := by
  intro V _ _ H X par hpar h e he hcr
  obtain ⟨f₀, hf₀, hf₀e, a, ha, b, hb, W, hW⟩ := hcr
  have haR : Rooted H X a := (fore_conn_mem_chords.1 he).2.1 a ha
  obtain ⟨xt, yt, yt', hx, hch, hne, hinv⟩ :=
    fore_conn_scan hpar hf₀ hf₀e W hb a 0 ha haR (fore_conn_inv_refl a)
  obtain ⟨δ, h1, h2, h3, h4, h5⟩ := fore_conn_lca hinv (show 0 + W.length ≤ h by omega)
  exact ⟨xt, yt, yt', δ, hx, hch, hne, h1, h2, h3, h4, h5⟩

/-- [FD-CONN] under the name requested by the round-2 task (type verbatim `ForeConnStmt`). -/
theorem fore_conn_proof : ForeConnStmt := fore_conn

end N
end SCForest
end CritFPTAS
